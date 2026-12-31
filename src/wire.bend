# ezhttp/src/wire: one request out and one response back, over
# bend-kit-wire's sockets. Its effects park on the runtime's event loop, so
# exchanges run side by side under IO.fork. bend-kit-dns resolves the host;
# TLS is bend-kit-wire's (OpenSSL 3 loaded at run time, BEND_LIBSSL to point
# at it).
#
# An exchange's answer is every octet of the response, packed (Received), or
# a failure: a non-zero status on its first line, then the reason
# (wirespec.bend wire.fail). Every decision is wirespec.bend's: the deadline
# (wire.ms.of), the octets sent (wire.payload), what a failed call is reported
# as (wire.fail) and when the response is whole (wire.read.count, else
# wire.read.next on a copy of the receive as text), so a server that keeps the
# connection open after a complete response is not waited on
# (laws/DeadlineIsTimeout.bend, laws/SendDeadlineFits.bend,
# laws/ReadsJudgedByCount.bend, laws/OctetBodiesSentUnchanged.bend,
# laws/FailuresReportedByPhase.bend; the sequencing is trusted in
# src/fetch.bend).
#
# Trusted, not proved: bend-kit-wire@0.4.9.0 (`Wire.connect`,
# `Wire.tls.connect`, `Wire.send.words.deadline`,
# `Wire.tls.send.words.deadline`, `Wire.recv.words`,
# `Wire.tls.recv.words`, `Wire.tls.close`),
# bend-kit-dns@0.6.0.2 (`Dns.resolve.literal.all`, `Dns.lookup.all`) and
# bend-kit-bytes@0.3.2.0 (`Bytes.from_string`, `Bytes.to_string`,
# `Bytes.length`, `Bytes.append`, `Bytes.concat`, `Bytes.find`,
# `Bytes.find.from`, `Bytes.slice`, `Bytes.new`) do what their comments say:
# `connect` connects to a numeric IPv4 or IPv6 address within its deadline
# and fails on text that is none; `tls.connect` checks the server's
# certificate chain and host name (or address, given one) within its
# deadline; `send.words.deadline` and `tls.send.words.deadline` send all
# `len` octets within their deadline, which is 1 to 2147483647 ms;
# `recv.words` and `tls.recv.words` answer at least one octet that arrived
# within the deadline, as many as are waiting up to `max`, and 0 octets once
# the server has closed (over TLS, once it has sent close_notify); a
# deadline of 0 is none; `tls.close` waits at most 250 ms for the server to
# close; `from_string` packs one octet per character (its low 8 bits) and
# `to_string` gives one character per octet; `length` answers the number of
# octets, `append` and `concat` put octets together in order, `find` answers
# where a run of octets first occurs (none when it does not) and `find.from`
# where it first occurs at or after an offset, `slice` gives the buffer back
# with a copy of up to `n` octets from an offset, and `new(0)` is no octets;
# `lookup.all` asks the OS resolver and answers every address. Name
# resolution is not bounded by the deadline. They are another project's code
# (github.com/paymog/bend-kit, Apache-2.0), pinned by hash in ez.toml and
# upgraded deliberately: foreign C and JS (`effs/wire.c`, `wire.js`,
# `effs/dns.c`, `dns.js`) over sockets, getaddrinfo and OpenSSL, and Bend
# over packed `Array<U32>` words that no law here reaches. bend-kit-wire
# ships no LAWS file, so nothing proves its comments. What the deadline is,
# what is sent, what a failure is reported as and when the answer is
# complete are proved (laws/DeadlineIsTimeout.bend,
# laws/SendDeadlineFits.bend, laws/OctetBodiesSentUnchanged.bend,
# laws/FailuresReportedByPhase.bend, laws/ReadsJudgedByCount.bend); bend-kit
# decides none of them.
import Base
import bend-kit-wire@0.4.9.0/wire.bend as W
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-kit-dns@0.6.0.2/dns.bend as Dns
import ./nodelay.bend as Sock
import ./wirespec.bend as Spec
import ./packed.bend as Packed
import ./limit.bend as Limit
import ./http.bend as Http

# the most octets one receive asks for
def wire.max() -> U32:
  65536

# the most receives one exchange makes
def wire.reads() -> Nat:
  65536n

# --- the socket calls, plain or over TLS ---

# close a socket, ending its TLS session when it has one
def wire.close(secure: Bool, s: Socket) -> IO(Unit):
  match secure:
    case True{}:
      W.tls.close(s)
    case False{}:
      Socket.close(s)

# the next octets a socket has received, packed four to a word
def wire.recv(
  secure: Bool,
  s: Socket,
  ms: U32
) -> IO(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match secure:
    case True{}:
      W.tls.recv.words(s, wire.max(), ms)
    case False{}:
      W.recv.words(s, wire.max(), ms)

# a send.words.deadline answer without its count of octets accepted
def wire.sent(
  r: Socket & (U32 & Result<&1, &1, U32 & String, Unit>)
) -> IO(Socket & Result<&1, &1, U32 & String, Unit>):
  (s, (n, res)) = r
  IO.pure(Socket & Result<&1, &1, U32 & String, Unit>, (s, res))

# send octets, bounded by the deadline (laws/SendDeadlineFits.bend)
def wire.send(
  secure: Bool,
  s: Socket,
  +len: U32,
  buf: Array<U32>,
  ms: U32
) -> IO(Socket & Result<&1, &1, U32 & String, Unit>):
  match secure:
    case True{}:
      IO.bind(Socket & (U32 & Result<&1, &1, U32 & String, Unit>),
        Socket & Result<&1, &1, U32 & String, Unit>,
        W.tls.send.words.deadline(s, len, buf, Spec.wire.ms.send(ms)),
        wire.sent)
    case False{}:
      IO.bind(Socket & (U32 & Result<&1, &1, U32 & String, Unit>),
        Socket & Result<&1, &1, U32 & String, Unit>,
        W.send.words.deadline(s, len, buf, Spec.wire.ms.send(ms)), wire.sent)

# the TLS handshake with the host, when the exchange is secure
def wire.shake(
  secure: Bool,
  s: Socket,
  host: String,
  ms: U32
) -> IO(Socket & Result<&1, &1, U32 & String, Unit>):
  match secure:
    case True{}:
      W.tls.connect(s, host, ms)
    case False{}:
      IO.pure(Socket & Result<&1, &1, U32 & String, Unit>, (s, Done{Unit{}}))

# --- reading the answer ---

# an exchange's answer: the failure it was reported with (a status other than
# 0 on its first line, then the reason, wirespec.bend wire.fail), or every
# octet of the response, packed
type Answer is Type:  # noqa: L001 holds packed Bytes, which no law reaches (trusted in src/fetch.bend)
  Failed{answer: String}
  Received{octets: Bytes.Bytes}

# how an exchange ended on its connection: broken, with how many octets of a
# response had come and what the failure is reported with, its socket closed;
# or heard, with every octet of the response and its socket still open
type End is Type:  # noqa: L001 holds a Socket and packed Bytes, which no law reaches (trusted in src/fetch.bend)
  Broken{got: U32, answer: String}
  Heard{octets: Bytes.Bytes, sock: Socket}

# how many octets a buffer holds, the buffer dropped
def wire.count(b: Bytes.Bytes) -> U32:
  Bytes.Bytes{len, _buf} = b
  len

# a failed call's end, the socket closed first
def wire.failed(
  +secure: Bool,
  s: Socket,
  got: U32,
  answer: String
) -> IO(End):
  IO.bind(Unit, End, wire.close(secure, s),
    _u => IO.pure(End, Broken{got, answer}))

# a judged read: read again, or answer what was received
def wire.loop.on(
  s: Socket,
  r: Spec.Read,
  acc: Bytes.Bytes,
  more: Socket -> Http.Hear -> Bytes.Bytes -> IO(End)
) -> IO(End):
  match r:
    case Spec.Again{h}:
      more(s)(h)(acc)
    case Spec.Heard{}:
      IO.pure(End, Heard{acc, s})

# a receive judged by a copy of it as text, dropped after the judging; the
# octets themselves are appended packed
def wire.loop.copied(
  s: Socket,
  h: Http.Hear,
  copy: Bytes.Bytes,
  acc: Bytes.Bytes,
  more: Socket -> Http.Hear -> Bytes.Bytes -> IO(End)
) -> IO(End):
  wire.loop.on(s, Spec.wire.read.next(h, Bytes.to_string(copy)), acc, more)

# what was received, with a head over what a JavaScript build takes, is not
# judged: the read ends, and packed.bend says why
def wire.loop.long(
  s: Socket,
  h: Http.Hear,
  r: Bytes.Bytes & Bool,
  copy: Bytes.Bytes,
  more: Socket -> Http.Hear -> Bytes.Bytes -> IO(End)
) -> IO(End):
  (acc, long) = r
  match long:
    case True{}:
      IO.pure(End, Heard{acc, s})
    case False{}:
      wire.loop.on(s, Spec.wire.read.next(h, Bytes.to_string(copy)), acc, more)

# only a JavaScript build looks how long the head is
def wire.loop.narrow(
  narrow: Bool,
  s: Socket,
  h: Http.Hear,
  r: Bytes.Bytes & Bytes.Bytes,
  acc: Bytes.Bytes,
  more: Socket -> Http.Hear -> Bytes.Bytes -> IO(End)
) -> IO(End):
  match narrow:
    case False{}:
      (kept, copy) = r
      wire.loop.copied(s, h, copy, Bytes.append(acc, kept), more)
    case True{}:
      (kept, copy) = r
      wire.loop.long(s, h, Packed.packed.long(Bytes.append(acc, kept)), copy,
        more)

# a read judged by its text, when its count alone does not decide it
def wire.loop.text(
  s: Socket,
  h: Http.Hear,
  piece: Bytes.Bytes,
  acc: Bytes.Bytes,
  more: Socket -> Http.Hear -> Bytes.Bytes -> IO(End)
) -> IO(End):
  IO.bind(U32, End, Limit.limit.narrow(0),
    n => wire.loop.narrow(U32.is_ne(n, 0), s, h,
      Bytes.slice(piece, 0, 4294967295), acc, more))

# a read judged by its count when that decides it
# (laws/ReadsJudgedByCount.bend)
def wire.loop.judge(
  s: Socket,
  h: Http.Hear,
  piece: Bytes.Bytes,
  acc: Bytes.Bytes,
  counted: Maybe<&2, Spec.Read>,
  more: Socket -> Http.Hear -> Bytes.Bytes -> IO(End)
) -> IO(End):
  match counted:
    case Some{r}:
      wire.loop.on(s, r, Bytes.append(acc, piece), more)
    case None{}:
      wire.loop.text(s, h, piece, acc, more)

# a receive's outcome: a failure is the answer
def wire.loop.un(
  +secure: Bool,
  +host: String,
  +port: U32,
  +ms: U32,
  +h: Http.Hear,
  acc: Bytes.Bytes,
  r: Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
  more: Socket -> Http.Hear -> Bytes.Bytes -> IO(End)
) -> IO(End):
  (s, res) = r
  match res:
    case Fail{(n, why)}:
      wire.failed(secure, s, wire.count(acc),
        Spec.wire.fail(Spec.Receive{}, host, port, ms, n, why))
    case Done{(+len, buf)}:
      wire.loop.judge(s, h, Bytes.Bytes{len, buf}, acc,
        Spec.wire.read.count(h, U32.to_nat(len)), more)

# receive until wirespec.bend says the answer is whole, the octets appended
# to what came before
def wire.loop(
  fuel: Nat,
  +secure: Bool,
  s: Socket,
  +host: String,
  +port: U32,
  +ms: U32,
  h: Http.Hear,
  acc: Bytes.Bytes
) -> IO(End):
  match fuel:
    case 0n:
      wire.failed(secure, s, wire.count(acc), Spec.wire.spent())
    case 1n+p:
      IO.bind(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>, End,
        wire.recv(secure, s, ms),
        r => wire.loop.un(secure, host, port, ms, h, acc, r,
          s2 => h2 => a2 => wire.loop(p, secure, s2, host, port, ms, h2, a2)))

# --- one exchange ---

# after the send: read the answer, or the send's failure
def wire.after.send(
  +secure: Bool,
  +host: String,
  +port: U32,
  +ms: U32,
  +method: String,
  r: Socket & Result<&1, &1, U32 & String, Unit>
) -> IO(End):
  (s, res) = r
  match res:
    case Fail{(n, why)}:
      wire.failed(secure, s, 0,
        Spec.wire.fail(Spec.Send{}, host, port, ms, n, why))
    case Done{_u}:
      wire.loop(wire.reads(), secure, s, host, port, ms, Spec.wire.got(method),
        Bytes.new(0))

# send the octets an exchange carries, then read its answer
def wire.put(
  +secure: Bool,
  s: Socket,
  +host: String,
  +port: U32,
  +ms: U32,
  +method: String,
  payload: Bytes.Bytes
) -> IO(End):
  Bytes.Bytes{+len, buf} = payload
  IO.bind(Socket & Result<&1, &1, U32 & String, Unit>, End,
    wire.send(secure, s, len, buf, ms),
    r => wire.after.send(secure, host, port, ms, method, r))

# after the handshake: send, or the handshake's failure (the socket closed
# plainly, as no TLS session was made)
def wire.after.shake(
  +secure: Bool,
  +host: String,
  +port: U32,
  +ms: U32,
  +method: String,
  payload: Bytes.Bytes,
  r: Socket & Result<&1, &1, U32 & String, Unit>
) -> IO(End):
  (s, res) = r
  match res:
    case Fail{(n, why)}:
      IO.bind(Unit, End, Socket.close(s),
        _u => IO.pure(End,
          Broken{0, Spec.wire.fail(Spec.Handshake{}, host, port, ms, n, why)}))
    case Done{_u}:
      wire.put(secure, s, host, port, ms, method, payload)

# after the connect: the handshake, on a socket that sends at once
# (src/nodelay.bend), or the connect's failure
def wire.after.connect(
  +secure: Bool,
  +host: String,
  +port: U32,
  +ms: U32,
  +method: String,
  payload: Bytes.Bytes,
  r: Result<&1, &1, U32 & String, Socket>
) -> IO(End):
  match r:
    case Fail{(n, why)}:
      IO.pure(End,
        Broken{0, Spec.wire.fail(Spec.Connect{}, host, port, ms, n, why)})
    case Done{s}:
      IO.bind(Socket, End, Sock.socket.nodelay(s), s2 =>
        IO.bind(Socket & Result<&1, &1, U32 & String, Unit>, End,
          wire.shake(secure, s2, host, ms),
          r2 => wire.after.shake(secure, host, port, ms, method, payload, r2)))

# a connect that failed tries the next address; one that worked is kept
def wire.dial.next(
  r: Result<&1, &1, U32 & String, Socket>,
  more: Unit -> IO(Result<&1, &1, U32 & String, Socket>)
) -> IO(Result<&1, &1, U32 & String, Socket>):
  match r:
    case Done{s}:
      IO.pure(Result<&1, &1, U32 & String, Socket>, Done{s})
    case Fail{e}:
      more(Unit{})

# connect to each address in turn until one connects; the last one's
# failure when none does
def wire.dial(
  rest: List<&2, String>,
  +first: String,
  +port: U32,
  +ms: U32
) -> IO(Result<&1, &1, U32 & String, Socket>):
  match rest:
    case []:
      W.connect(first, port, ms)
    case ip <> t:
      IO.bind(Result<&1, &1, U32 & String, Socket>,
        Result<&1, &1, U32 & String, Socket>,
        W.connect(first, port, ms),
        r => wire.dial.next(r, _u => wire.dial(t, ip, port, ms)))

# after the resolve: connect, or the resolve's failure (no address at all is
# ENOENT, as bend-kit-dns reports a name with none)
def wire.after.resolve(
  +secure: Bool,
  +host: String,
  +port: U32,
  +ms: U32,
  +method: String,
  payload: Bytes.Bytes,
  r: Result<&1, &1, U32 & String, List<&2, String>>
) -> IO(End):
  match r:
    case Fail{(n, why)}:
      IO.pure(End,
        Broken{0, Spec.wire.fail(Spec.Resolve{}, host, port, ms, n, why)})
    case Done{[]}:
      IO.pure(End,
        Broken{0, Spec.wire.fail(Spec.Resolve{}, host, port, ms, 2, "")})
    case Done{ip <> t}:
      IO.bind(Result<&1, &1, U32 & String, Socket>, End,
        wire.dial(t, ip, port, ms),
        c => wire.after.connect(secure, host, port, ms, method, payload, c))

# the OS resolver's addresses, NUL-separated, as a list
def wire.looked(
  r: Result<&1, &1, U32 & String, String>
) -> IO(Result<&1, &1, U32 & String, List<&2, String>>):
  match r:
    case Fail{e}:
      IO.pure(Result<&1, &1, U32 & String, List<&2, String>>, Fail{e})
    case Done{text}:
      IO.pure(Result<&1, &1, U32 & String, List<&2, String>>,
        Done{Dns.lookup.split(text)})

# a host's addresses: a numeric address or localhost as it is, else the OS
# resolver's answer
def wire.resolve(
  +host: String,
  literal: List<&2, String>
) -> IO(Result<&1, &1, U32 & String, List<&2, String>>):
  match literal:
    case []:
      IO.bind(Result<&1, &1, U32 & String, String>,
        Result<&1, &1, U32 & String, List<&2, String>>,
        Dns.lookup.all(String.to_lower(host)), wire.looked)
    case ip <> t:
      IO.pure(Result<&1, &1, U32 & String, List<&2, String>>, Done{ip <> t})

# an exchange on a new connection: the octets it carries sent to its host,
# and its answer read
def wire.fresh(
  +secure: Bool,
  +ms: U32,
  +host: String,
  +port: U32,
  +method: String,
  payload: Bytes.Bytes
) -> IO(End):
  IO.bind(Result<&1, &1, U32 & String, List<&2, String>>, End,
    wire.resolve(host, Dns.resolve.literal.all(host)),
    r => wire.after.resolve(secure, host, port, ms, method, payload, r))

# an exchange's answer, the socket closed
def wire.finish(secure: Bool, e: End) -> IO(Answer):
  match e:
    case Broken{_got, answer}:
      IO.pure(Answer, Failed{answer})
    case Heard{octets, s}:
      IO.bind(Unit, Answer, wire.close(secure, s),
        _u => IO.pure(Answer, Received{octets}))

# the octets of a request, its head's before its body's
def wire.octets(req: String, tail: Bytes.Bytes) -> Bytes.Bytes:
  Bytes.append(Bytes.from_string(Spec.wire.payload(req)), tail)

# a request with this method, sent to a host as wirespec.bend says, with
# its tail of octets after it, every call bounded by the deadline; its whole
# answer
def wire.run(
  +secure: Bool,
  +ms: U32,
  +host: String,
  +port: U32,
  +method: String,
  req: String,
  tail: Bytes.Bytes
) -> IO(Answer):
  IO.bind(End, Answer,
    wire.fresh(secure, ms, host, port, method, wire.octets(req, tail)),
    e => wire.finish(secure, e))

# a request sent to a host, its tail of octets after it, and its whole answer
# read back, with the default deadline
def wire.talk(
  secure: Bool,
  host: String,
  port: U32,
  method: String,
  req: String,
  tail: Bytes.Bytes
) -> IO(Answer):
  wire.run(secure, Spec.wire.ms.of(None{}), host, port, method, req, tail)

# the same exchange, bounded by a timeout in milliseconds
def wire.talk.timed(
  secure: Bool,
  ms: U32,
  host: String,
  port: U32,
  method: String,
  req: String,
  tail: Bytes.Bytes
) -> IO(Answer):
  wire.run(secure, Spec.wire.ms.of(Some{ms}), host, port, method, req, tail)
