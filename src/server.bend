# ezhttp/src/server: listen, accept, and serve each connection on its own
# fork: parse a request, write its response, and so on with the next for as
# long as the connection goes on (RFC 9112 §9.3). Sockets are Base's (listen)
# and bend-kit-wire's (accept, recv and send.words.deadline, each with a
# deadline), whose effects park on the event loop, so connections overlap.
# What arrives stays packed octets: a request's head is read as text, and a
# body whose length the head gives is cut out of them (src/held.bend).
# A `_with` serve hands the handler a context value and the request as text
# with its body's octets, and takes a reply as text, packed octets or a
# stream of octet chunks; the plain serves are those with a text handler.
# Every decision after an effect is step.bend's or http.bend's, proved under
# laws/ (the server's guarantees, such as laws/BadRequestAnswers400.bend);
# this module runs the effects in order (trusted below).
#
# Trusted, not proved: Base's TCP effects (listen, accept, send) and
# bend-kit-wire's `recv` on an accepted socket report a failure as `Fail`
# and never end the process themselves; `recv.words` answers the octets that
# arrived, packed as `Bytes` holds them, and no octets once the peer has
# closed. They
# are foreign C in Bend's runtime (`effs/tcp_*.c`) and in bend-kit-wire
# (`effs/wire.c`), which no law reaches.
#
# Trusted, not proved: bend-kit-wire's `recv` and `send.words.deadline` given
# a deadline of `ms` answer once it has passed, a `recv` with ETIMEDOUT (110)
# when nothing arrived, and Base's `IO.now` counts ms and never goes back.
# With them a client holds a connection no longer than
# laws/ClientsGetBoundedTime.bend and laws/IdleConnectionIsClosed.bend say,
# apart from the time the handler takes and the time the server spends on
# other work.
#
# Trusted, not proved: bend-kit-bytes' `slice`, `concat` and `to_string` copy
# the octets they are asked for, in order, and `find` gives the first place
# an octet sequence is at. With them a request whose head arrived whole and
# gives its body's length is `held.whole` of the text before its first blank
# line, the octets after it that the length counts, and those after them,
# which is the request laws/HeldRequestIsTheRequest.bend is about; the server
# stops receiving for it at `held.there`. Every other request is followed as
# text, one character for each octet, but for a head that has not ended and is
# within its limit: that is kept in the pieces it came in, each searched with
# `find` and read at its first 3 and last 3 octets
# (laws/HeadSearchedInItsOctets.bend). Once it ends they are put together and
# the request is one whose head arrived whole, as is one that starts with what
# the request before it left. What follows a request read from its octets is
# kept beside it as octets (`Taken`), its text never made: the request is read
# with nothing left, and the next one starts with those octets
# (laws/WhatFollowsIsHandedOn.bend says the two readings differ in nothing
# else). What follows a request read as text is its text, turned back with
# `from_string`, which keeps each character's octet.
#
# A plain head is read in one pass over its text (src/headscan.bend) and is
# never split into lines: what comes after it, what is heard of it, whether it
# is owed `100 Continue` and what is held with its body, chunked or not, are
# what the lines would have given (laws/HeadReadInOnePass.bend). Trusted here
# as for the other reading: that the octets cut are the ones the length counts,
# those after them kept; and, where such a request ends some other way than
# whole, that its head's text made again from its octets is the text it was.
# Where the pass reads no head, its lines are read.
#
# Trusted, not proved: Base's `Chan.try_send` and `Chan.try_recv` with a
# timeout of 0 answer at once, the first with `Ready` when the channel has
# room, the second with `Ready` when the channel is closed, and every fork
# that shares a channel sees its close.
#
# Trusted, not proved: this module acts on step.bend's answers in order. It
# listens, then accepts with bend-kit-wire's `accept.deadline` one connection
# at a time, and serves each accepted connection on its own fork
# (`IO.spawn`); with a concurrency limit `max` other than 0 it takes a slot
# before forking and gives it back when the connection is closed, so at most
# `max` connections are served at once. Before each receive after a request's
# first and before each next request it gives the other forks their turn
# (`IO.sleep(0)`), as an effect that answers at once does not. On each connection it has the socket
# send at once (src/nodelay.bend), then receives the request, keeping where
# it stands (`step.read.more` of each receive's octets, or how many octets
# there are of a body whose length is known; of a request whose head has not
# ended only the end of its text, `step.stand`, the pieces put together once
# it has, laws/HeadInPiecesSearchedOnce.bend, and so of an unended size line
# or trailer section of a chunked body,
# laws/ChunkLineInPiecesSearchedOnce.bend), until `step.wait.done` or
# `held.there` says nothing more is needed
# (laws/RequestReadUntilWhole.bend), the peer closes, or 65536 receives have
# been made, each receive with the deadline `step.time.ms` gives it by what
# `IO.now` says then. Between two receives it sends `expect.reply` when
# src/expect.bend says so of what the first one brought
# (laws/ContinueIsSentWhenAsked.bend), and passes over a failure of that send.
# The receives of a request read as text also end once `step.read.done` says
# it is refused, and no `expect.reply` is sent for it. After the last reply of
# a connection, a handler's or its own, it ends the sending side
# (src/shut.bend), receives with the deadlines `step.linger.ms` gives and
# drops what arrives, until the client closes, a receive fails or the time is
# 0, then closes (laws/ReplyIsNotCut.bend). A client that has said it sends no
# more, after a short reply and with nothing of its own waiting, is closed at
# once. A head found in one receive is within the limit, as a receive takes at
# most 65536 octets; when `step.large` says the length it gives is over the
# body's limit, the request is refused there, with no receive and no
# `expect.reply` (laws/OversizedBodiesAreRefused.bend).
# A failed receive is `step.heard`'s: its reply is
# written, or its line logged (laws/ClientsGetBoundedTime.bend), and the
# connection ends. It parses the request with `step.asked`, or takes
# `held.whole`'s, calls the handler only for a `Call`, with the serve's
# context, the request `step.text` gives and its body's octets, whose text for
# a text handler is `held.text` (laws/HeldBodyIsItsText.bend), writes the
# reply `step.shape` shapes (a text reply as the
# UTF-8 of `step.text.sent.said`, a packed octets reply as
# `step.octets.head.said` and its
# octets, or `step.bare.head` alone, a streamed one as `step.stream.sent`,
# then each chunk the channel
# gives as `chunk.frame` writes it until the channel is closed, then
# `chunk.end`; a send of it that fails closes the channel) with
# bend-kit-wire's `send.words.deadline`, each text or octets
# in pieces of `step.piece` octets, one after another, each with the deadline
# `step.send.ms` gives it.
#
# What comes after the reply is what `step.asked` said, unless `next.reply`
# says that this reply ends the connection, or `step.leaves` that it is to
# make room (laws/ConnectionsMakeRoom.bend): the first asked of the `open`
# channel, the second of the slots, both just before the head is written, so
# that the head says what is then done. With `Ends` the connection is ended. With
# `Goes` the octets that are left are the start of the next request, and are
# read as the first ones were; when none is left, the connection is idle: it receives
# with the deadlines `step.idle.ms` gives (laws/IdleConnectionIsClosed.bend)
# until `step.woke` says a request has begun or the client is gone, its time
# is over, or `step.leaves` says to go, which it asks after each deadline that
# passes. A connection carries at most 2^32 - 1 requests. A lost connection's
# line is written to stderr and the socket closed. `http.serve`, `http.serve_with`, `http.serve_io`,
# `http.serve_io_with` and `http.serve_opts` stop accepting after `limit`
# connections, a failed accept counting as one and an accept whose deadline
# passed not counting, and return once every connection they forked is
# closed: the `open` channel is closed just before the last connection is
# forked, so that one ends after its first reply, and the others after their
# next, or within `step.idle.look` ms when they are idle; `http.serve_forever`, `http.serve_forever_with` and
# `http.serve_forever_opts` do not stop. It is IO sequencing over Base's and
# bend-kit-wire's effects and the runtime's `IO.spawn` and channels: the
# checker cannot run an IO program and no law can state what happens after an
# effect, or which fork runs when. The serve_forever defs are also `@unsafe`
# recursion, outside the termination check.
import Base
import bend-kit-wire@0.4.9.0/wire.bend as W
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./limit.bend as Limit
import ./log.bend as Log
import ./nodelay.bend as Sock
import ./held.bend as Held
import ./http.bend as Http
import ./cors.bend as Cors
import ./expect.bend as Expect
import ./next.bend as Next
import ./packed.bend as Packed
import ./safe.bend as Safe
import ./headscan.bend as Head
import ./chunkscan.bend as Chunk
import ./chunkline.bend as Line
import ./step.bend as Step
import ./stop.bend as Stop
import ./shut.bend as Shut
import ./idle.bend as Idle
import ./wirespec.bend as Spec

# what the handler of an octets serve gets: a request, its head as text
# (step.text) and its body's octets as they arrived
type Raw is Type:  # noqa: L001 it holds Bytes; step.text and held.whole fill it
  Raw{method: String, target: String, headers: List<&2, Http.Header>,
    bytes: Bytes.Bytes}

# what a `_with` handler gets: the request as text (step.text) and its
# body's octets as they arrived (step.octets)
type Req is Type:  # noqa: L001 it holds Bytes; step.text and step.octets fill it
  Req{method: String, target: String, headers: List<&2, Http.Header>,
    body: String, bytes: Bytes.Bytes}

# what a `_with` handler answers: a text body (written as UTF-8), packed
# octets written unchanged, or a stream of octet chunks from a channel,
# written chunked until the channel is closed
# (laws/ReplyHeadFramesBody.bend, laws/StreamedRepliesAreChunked.bend). The
# server closes the channel itself when the reply is bare or its client is
# lost: a send then answers `Fail`
type Answer is Type:  # noqa: L001 it holds Bytes and a channel; the reply laws cover its writing
  TextReply{status: U32, headers: List<&2, Http.Header>, body: String}
  OctetsReply{status: U32, headers: List<&2, Http.Header>, bytes: Bytes.Bytes}
  StreamReply{status: U32, headers: List<&2, Http.Header>,
    chunks: Chan(Bytes.Bytes)}

# the most octets one receive asks for
def server.max() -> U32:
  65536

# the most receives one request takes
def server.reads() -> Nat:
  65536n

# how long one accept waits before it is asked again, in ms
def server.wait() -> U32:
  3600000

# how long a client gets, in ms, on top of 2 ms for each octet, when the
# caller does not say (laws/ClientsGetBoundedTime.bend)
def server.client.ms() -> U32:
  60000

# the most requests one connection carries
def server.requests() -> Nat:
  4294967295n

# how many idle accepts in a row a limited serve allows before it stops
def server.idles() -> Nat:
  1000000n

# how long a failed accept waits before the next, so EMFILE does not spin
def server.pause() -> U32:
  100

# listen on a host address and port, e.g. "127.0.0.1" or "0.0.0.0"
def server.listen(host: String, port: U32) -> IO(Listener):
  IO.try(Listener, TCP.listen(host, port))

# accept one connection, waiting at most server.wait() ms
def server.accept.un(
  r: Listener & Result<&1, &1, U32 & String, Socket>
) -> IO(Listener & Step.Accept<Socket>):
  (lst, res) = r
  IO.pure(Listener & Step.Accept<Socket>, (lst, Step.step.accepted(Socket, res)))

def server.accept(listener: Listener) -> IO(Listener & Step.Accept<Socket>):
  IO.bind(Listener & Result<&1, &1, U32 & String, Socket>,
    Listener & Step.Accept<Socket>,
    W.accept.deadline(listener, server.wait()), server.accept.un)

# a lost connection logs its line and closes
def server.lose(sock: Socket, line: String) -> IO(Unit):
  IO.bind(Unit, Unit, Log.log.err(line), _u => Socket.close(sock))

# --- one send ---

# after a send: the socket, or the line of a lost connection
def server.sent.un(
  r: Socket & (U32 & Result<&1, &1, U32 & String, Unit>)
) -> IO(Socket & Step.Got<Unit>):
  (sock, (_n, res)) = r
  IO.pure(Socket & Step.Got<Unit>, (sock, Step.step.got(Unit, "write", res)))

# one send, to a client that gets `wait` ms
# (laws/ClientsGetBoundedTime.bend)
def server.send.one(
  sock: Socket,
  wait: Nat,
  b: Bytes.Bytes
) -> IO(Socket & Step.Got<Unit>):
  Bytes.Bytes{+len, buf} = b
  IO.bind(Socket & (U32 & Result<&1, &1, U32 & String, Unit>),
    Socket & Step.Got<Unit>,
    W.send.words.deadline(sock, len, buf, U32.from_nat(
      Step.step.send.ms(Step.step.longest(), wait, U32.to_nat(len)))),
    server.sent.un)

# after an interim response: a send that failed is passed over, as the receive
# that comes next says the same
def server.continue.sent(r: Socket & Step.Got<Unit>) -> IO(Socket):
  (sock, _got) = r
  IO.pure(Socket, sock)

# the interim response of a client that holds its body back until it hears one
# (laws/ContinueIsSentWhenAsked.bend), then the rest
def server.continue(
  -A: Type,
  sock: Socket,
  t: Step.Time,
  asks: Bool,
  rest: Socket -> IO(Socket & A)
) -> IO(Socket & A):
  match asks:
    case False{}:
      rest(sock)
    case True{}:
      IO.bind(Socket, Socket & A, IO.bind(Socket & Step.Got<Unit>,
        Socket, server.send.one(sock, Step.step.time.wait(t),
          Bytes.from_string(Expect.expect.reply())), server.continue.sent),
        rest)

# let the other forks have their turn: a receive with octets waiting answers at
# once, so a client that sends as fast as the server reads would keep the rest
# of the server waiting for as long as its request lasts
def server.turn(-A: Type, rest: IO(A)) -> IO(A):
  IO.bind(Unit, A, IO.sleep(0), _u => rest)

# --- reading a request ---

# what is held of a request, and the octets after it that were not made text:
# the next one starts with them, or with what `held` says is left, never both
type Taken is Type:  # noqa: L001 it holds Bytes; the reading of a request fills it
  Taken{held: Held.Held, rest: Bytes.Bytes}

# held with no octets beside it
def server.taken(sock: Socket, held: Held.Held) -> IO(Socket & Taken):
  IO.pure(Socket & Taken, (sock, Taken{held, Bytes.new(0)}))

# what was heard when it is no request: nothing is answered for it that the
# client's version would change
def server.told(
  r: Socket & Step.Heard,
  +seen: String
) -> IO(Socket & Taken):
  (sock, heard) = r
  server.taken(sock, Held.Told{heard, False{}, seen, seen})

# the request once it has all arrived (or is refused, the peer closed, or the
# receives ran out): its pieces put together and parsed, and what is left of
# them for the next (laws/RequestsTakenInTurn.bend,
# laws/OversizedHeadsAreRefused.bend, laws/OversizedBodiesAreRefused.bend)
def server.read.done(
  sock: Socket,
  ps: List<&2, String>,
  t: Step.Time,
  most: Nat
) -> IO(Socket & Taken):
  +raw = Spec.wire.join(ps)
  server.taken(sock, Held.Told{Step.step.asked.within(most, raw,
    Step.step.time.octets(t)), Step.step.old.text(raw), raw, raw})

# octets that arrived: stop when nothing more is needed, else read again
def server.read.more(
  sock: Socket,
  +ps: List<&2, String>,
  +w: Step.Reading,
  +t: Step.Time,
  done: Bool,
  rest: Socket -> List<&2, String> -> Step.Reading -> Step.Time -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  match done:
    case True{}:
      server.read.done(sock, ps, t, Step.step.read.most(w))
    case False{}:
      rest(sock)(ps)(w)(t)

# octets added to the pieces: is more of the request still to come?
def server.read.add(
  sock: Socket,
  +ps: List<&2, String>,
  +w: Step.Reading,
  t: Step.Time,
  rest: Socket -> List<&2, String> -> Step.Reading -> Step.Time -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  server.read.more(sock, ps, w, t, Step.step.read.done(w), rest)

# octets that arrived, and where the request stands with them: the interim
# response if it asks for one and is not refused, then on
def server.read.heard(
  sock: Socket,
  +ps: List<&2, String>,
  +w: Step.Reading,
  +t: Step.Time,
  asks: Bool,
  rest: Socket -> List<&2, String> -> Step.Reading -> Step.Time -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  server.continue(Taken, sock, t, Step.step.continues(w, asks),
    s => server.read.add(s, ps, w, t, rest))

# octets that arrived and are not all there is to do: where the request stands
# with them, from all the text of it if its head had not ended
def server.read.seen(
  sock: Socket,
  +ps: List<&2, String>,
  +r: Step.Reading,
  +t: Step.Time,
  +text: String,
  rest: Socket -> List<&2, String> -> Step.Stand -> Step.Time -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  server.read.heard(sock, text <> ps,
    Step.step.read.more(r, text, Step.step.time.octets(t)), t,
    Expect.expect.text(Step.step.read.wait(r), text),
    s => p => w => u => rest(s)(p)(Step.step.stand(w))(u))

# a head or a line that goes on is kept without being read
# (laws/HeadInPiecesSearchedOnce.bend,
# laws/ChunkLineInPiecesSearchedOnce.bend); anything else is seen to
def server.read.piece(
  sock: Socket,
  +ps: List<&2, String>,
  +st: Step.Stand,
  +t: Step.Time,
  +text: String,
  quiet: Bool,
  rest: Socket -> List<&2, String> -> Step.Stand -> Step.Time -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  match quiet:
    case True{}:
      rest(sock)(text <> ps)(Step.step.stand.more(st, text))(t)
    case False{}:
      server.read.seen(sock, ps,
        Step.step.stand.reading(st, _u => Spec.wire.join(ps)), t, text, rest)

# octets that arrived, or none once the peer has closed
def server.read.text(
  sock: Socket,
  +ps: List<&2, String>,
  +st: Step.Stand,
  +t: Step.Time,
  +text: String,
  closed: Bool,
  rest: Socket -> List<&2, String> -> Step.Stand -> Step.Time -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  match closed:
    case True{}:
      server.read.done(sock, ps, t, Step.step.stand.most(st))
    case False{}:
      +u = Step.step.time.more(t, text)
      server.read.piece(sock, ps, st, u, text,
        Step.step.stand.quiet(st, text, Step.step.time.octets(u)), rest)

# a receive's answer: a failure is judged by what has arrived
# (laws/ClientsGetBoundedTime.bend), no octets is the peer closing, octets go
# onto the pieces
def server.read.got(
  +ps: List<&2, String>,
  st: Step.Stand,
  t: Step.Time,
  r: Socket & Result<&1, &1, U32 & String, String>,
  rest: Socket -> List<&2, String> -> Step.Stand -> Step.Time -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  (sock, res) = r
  match res:
    case Fail{(code, why)}:
      server.told((sock, Step.step.heard(code, why, t)), Spec.wire.join(ps))
    case Done{+text}:
      server.read.text(sock, ps, st, t, text, String.is_empty(text), rest)

# receive, for as long as the client has left
def server.read.recv(
  sock: Socket,
  t: Step.Time
) -> IO(Socket & Result<&1, &1, U32 & String, String>):
  server.turn(Socket & Result<&1, &1, U32 & String, String>,
    IO.bind(Nat, Socket & Result<&1, &1, U32 & String, String>, IO.now(),
      now => W.recv(sock, server.max(),
        U32.from_nat(Step.step.time.ms(Step.step.longest(), t, now)))))

# receive until the head and the body it frames have arrived, the peer
# closes, the client's time is over, or the receives run out
def server.read.go(
  fuel: Nat,
  sock: Socket,
  +ps: List<&2, String>,
  +st: Step.Stand,
  +t: Step.Time
) -> IO(Socket & Taken):
  match fuel:
    case 0n:
      server.read.done(sock, ps, t, Step.step.stand.most(st))
    case 1n+f:
      IO.bind(Socket & Result<&1, &1, U32 & String, String>,
        Socket & Taken,
        server.read.recv(sock, t),
        r => server.read.got(ps, st, t, r,
          s => p => v => u => server.read.go(f, s, p, v, u)))

# a request some of which has arrived, as text, once it is known whether all
# of it has: parse it, or receive the rest
def server.text.at(
  sock: Socket,
  +text: String,
  +w: Step.Reading,
  +t: Step.Time,
  done: Bool
) -> IO(Socket & Taken):
  match done:
    case True{}:
      server.read.done(sock, [text], t, Step.step.read.most(w))
    case False{}:
      server.read.go(server.reads(), sock, [text], Step.step.stand(w), t)

# a request some of which has arrived, read as text, for a client whose time
# is `t`
def server.text.go(
  sock: Socket,
  +text: String,
  +t: Step.Time,
  most: Nat
) -> IO(Socket & Taken):
  +w = Step.step.read.of(most, text, Step.step.time.octets(t))
  server.continue(Taken, sock, t,
    Step.step.continues(w, Expect.expect.text(Step.Head{""}, text)),
    s => server.text.at(s, text, w, t, Step.step.read.done(w)))

# --- a body that stays in its octets (src/held.bend) ---

# receive octets, for as long as the client has left
def server.octets.recv(
  sock: Socket,
  t: Step.Time
) -> IO(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>):
  IO.bind(Nat, Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
    IO.now(), now => W.recv.words(sock, server.max(),
      U32.from_nat(Step.step.time.ms(Step.step.longest(), t, now))))

# the same for a connection's first receive, which waits for a request
def server.octets.recv.first(
  sock: Socket,
  t: Step.Time
) -> IO(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>):
  IO.bind(Nat, Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
    IO.now(), now => Stop.stop.recv(sock, server.max(),
      U32.from_nat(Step.step.time.ms(Step.step.longest(), t, now))))

# the pieces in order, each appended to what came before it. `Bytes.concat`
# holds a call for every piece, and a JavaScript build runs out of stack some
# tens of thousands of calls in: a body sent an octet at a time ended it
def server.octets.joined(
  parts: List<&1, Bytes.Bytes>,
  so_far: Bytes.Bytes
) -> Bytes.Bytes:
  match parts:
    case Nil{}:
      so_far
    case Con{b, t}:
      server.octets.joined(t, Bytes.append(so_far, b))

# the pieces that arrived, the last one first, as one
def server.octets.join(parts: List<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match parts:
    case Con{b, Nil{}}:
      b
    case parts:
      server.octets.joined(List.reverse(&1, Bytes.Bytes, parts), Bytes.new(0))

# a request that ends before its body does, read as the text there is of it;
# none when nothing of it arrived
# (laws/ClosedBeforeARequestIsNotAnswered.bend)
def server.octets.short(
  sock: Socket,
  parts: List<&1, Bytes.Bytes>
) -> IO(Socket & Taken):
  +raw = Bytes.to_string(server.octets.join(parts))
  server.taken(sock, Held.Told{Step.step.closed(raw), Step.step.old.text(raw),
    raw, raw})

# a request whose head has arrived and whose body is awaited: held by its
# head's lines, or by what the pass read of it (src/headscan.bend), with where
# its body starts and how many octets its head gives it
type Wanted is Data:  # noqa: L001 holds the loop's state, trusted here
  Lined{want: Held.Want}
  Passed{request: Head.Read, at: U32, size: Nat}

# where its body starts
def server.wanted.at(w: Wanted) -> U32:
  match w:
    case Lined{want}:
      Held.Want{_before, _ls, at, _size} = want
      at
    case Passed{_r, at, _size}:
      at

# whether its body is among this many octets received
def server.wanted.there(w: Wanted, have: Nat) -> Bool:
  match w:
    case Lined{want}:
      Held.held.there(want, have)
    case Passed{_r, at, size}:
      Held.held.there(Held.Want{"", [], at, size}, have)

# whether `100 Continue` is to be sent, `have` octets having arrived
# (laws/HeadReadInOnePass.bend)
def server.wanted.expect(w: Wanted, have: Nat) -> Bool:
  match w:
    case Lined{want}:
      Expect.expect.held(want, have)
    case Passed{r, at, _size}:
      Safe.all.step(Nat.is_eq(have, U32.to_nat(at)), _u => Head.expects(r))

# the text of its head and the blank line, `head` being its octets: made only
# for a request that ends some other way than whole
def server.wanted.read(w: Wanted, head: Bytes.Bytes) -> String:
  match w:
    case Lined{want}:
      Held.held.read(want)
    case Passed{_r, _at, _size}:
      Http.head.open(Bytes.to_string(head)) ++ "\r\n\r\n"

# what is held of it once its body, `body`, has arrived
# (laws/HeadReadInOnePass.bend)
def server.wanted.chunked(
  w: Wanted,
  body: Bytes.Bytes,
  left: Maybe<&2, String>
) -> Held.Held:
  match w:
    case Lined{want}:
      Held.held.chunked.whole(want, body, left)
    case Passed{r, _at, _size}:
      Head.chunks(r, body, left)

# a request whose body has been cut out, `more` octets from `end` on being
# what is after it: kept in their octets, so that requests sent one after
# another cost no more the more of them wait
# (laws/WhatFollowsIsHandedOn.bend)
def server.octets.cut(
  sock: Socket,
  w: Held.Want,
  +end: U32,
  +more: U32,
  r: Bytes.Bytes & Bytes.Bytes
) -> IO(Socket & Taken):
  (b, body) = r
  IO.pure(Socket & Taken, (sock,
    Taken{Held.held.whole(w, body, ""), Packed.packed.copy(b, end, more)}))

# the body cut out of what arrived, `more` octets from `end` on being what is
# after it, kept in their octets (laws/WhatFollowsIsHandedOn.bend)
def server.read.cut(
  sock: Socket,
  r: Head.Read,
  +end: U32,
  +more: U32,
  s: Bytes.Bytes & Bytes.Bytes
) -> IO(Socket & Taken):
  (b, body) = s
  IO.pure(Socket & Taken,
    (sock, Taken{Head.whole(r, body, ""), Packed.packed.copy(b, end, more)}))

# a request whose body has all arrived, among `have` octets
def server.octets.whole(
  sock: Socket,
  w: Wanted,
  +have: Nat,
  parts: List<&1, Bytes.Bytes>
) -> IO(Socket & Taken):
  match w:
    case Lined{want}:
      Held.Want{+before, +ls, +at, +size} = want
      +n = U32.from_nat(size)
      server.octets.cut(sock, Held.Want{before, ls, at, size}, U32.add(at, n),
        U32.sub(U32.from_nat(have), U32.add(at, n)),
        Bytes.slice(server.octets.join(parts), at, n))
    case Passed{r, +at, size}:
      +n = U32.from_nat(size)
      server.read.cut(sock, r, U32.add(at, n),
        U32.sub(U32.from_nat(have), U32.add(at, n)),
        Bytes.slice(server.octets.join(parts), at, n))

# octets that arrived: none once the peer has closed
def server.octets.some(
  sock: Socket,
  parts: List<&1, Bytes.Bytes>,
  +n: U32,
  words: Array<U32>,
  closed: Bool,
  rest: Socket -> List<&1, Bytes.Bytes> -> U32 -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  match closed:
    case True{}:
      server.octets.short(sock, parts)
    case False{}:
      rest(sock)(Bytes.Bytes{n, words} <> parts)(n)

# the text of the head of the request awaited, if one is, for a receive that
# failed
def server.octets.seen(
  w: Maybe<&2, Wanted>,
  parts: List<&1, Bytes.Bytes>
) -> String:
  match w:
    case None{}:
      ""
    case Some{+q}:
      server.wanted.read(q, Packed.packed.copy(server.octets.join(parts), 0,
        U32.sub(server.wanted.at(q), 4)))

# a receive's answer: a failure is judged by what has arrived
def server.octets.got(
  w: Maybe<&2, Wanted>,
  parts: List<&1, Bytes.Bytes>,
  t: Step.Time,
  r: Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
  rest: Socket -> List<&1, Bytes.Bytes> -> U32 -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  (sock, res) = r
  match res:
    case Fail{(code, why)}:
      server.told((sock, Step.step.heard(code, why, t)),
        server.octets.seen(w, parts))
    case Done{(+n, words)}:
      server.octets.some(sock, parts, n, words, U32.is_eq(n, 0), rest)

# receive until the body has arrived, the peer closes, the client's time is
# over, or the receives run out
def server.octets.body(
  fuel: Nat,
  sock: Socket,
  +w: Wanted,
  parts: List<&1, Bytes.Bytes>,
  +t: Step.Time,
  there: Bool
) -> IO(Socket & Taken):
  match fuel there:
    case _ True{}:
      server.octets.whole(sock, w, Step.step.time.octets(t), parts)
    case 0n False{}:
      server.octets.short(sock, parts)
    case 1n+f False{}:
      IO.bind(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
        Socket & Taken,
        server.turn(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
          server.octets.recv(sock, t)),
        r => server.octets.got(Some{w}, parts, t, r, s => ps => k =>
          +u = Step.step.time.heard(t, U32.to_nat(k))
          server.octets.body(f, s, w, ps, u,
            server.wanted.there(w, Step.step.time.octets(u)))))

# the same, once the head has arrived
def server.octets.from(
  sock: Socket,
  +w: Wanted,
  b: Bytes.Bytes,
  +t: Step.Time
) -> IO(Socket & Taken):
  server.octets.body(server.reads(), sock, w, [b], t,
    server.wanted.there(w, Step.step.time.octets(t)))

# --- the head (RFC 9112 §2.1) ---

# what is told of a request read from a head with nothing after it to wait
# for, `rest` being the octets after it: a bad one with the text of its
# octets, for its method (laws/RefusedHeadHasNoBody.bend)
def server.head.asked(
  sock: Socket,
  req: Http.Request,
  next: Next.Next,
  old: Bool,
  b: Bytes.Bytes,
  rest: Bytes.Bytes
) -> IO(Socket & Taken):
  match req:
    case Http.Bad{why}:
      server.taken(sock, Held.Told{Step.Asked{Http.Bad{why}, next}, old, "",
        Bytes.to_string(b)})
    case Http.Request{method, target, headers, body}:
      IO.pure(Socket & Taken, (sock, Taken{Held.Told{Step.Asked{
        Http.Request{method, target, headers, body}, next}, old, "", ""},
        rest}))

# the same of what was heard, which is always a request
def server.head.told(
  sock: Socket,
  heard: Step.Heard,
  old: Bool,
  b: Bytes.Bytes,
  rest: Bytes.Bytes
) -> IO(Socket & Taken):
  match heard:
    case Step.Asked{req, next}:
      server.head.asked(sock, req, next, old, b, rest)
    case other:
      server.taken(sock, Held.Told{other, old, "", ""})

# a request with nothing after its head to wait for: what there is after it is
# the next one's, and is kept in its octets (laws/WhatFollowsIsHandedOn.bend)
def server.head.alone(
  sock: Socket,
  h: Held.Head,
  r: Bytes.Bytes & Bytes.Bytes
) -> IO(Socket & Taken):
  Held.Head{before, +ls, fault} = h
  (b, rest) = r
  server.head.told(sock, Held.held.alone.of(Held.Head{before, ls, fault}, ""),
    Step.step.old(ls), b, rest)

# --- a chunked body in its octets (src/chunkscan.bend) ---
#
# Trusted, not proved: the receives, the counts given to held.chunk.see and
# held.chunk.over, and that a verdict ends the loop

# what is kept beside where the body stands: its head, the client's time and
# the limit on the body
type Chunking is Type:  # noqa: L001 it holds the loop's state, trusted here
  Chunking{want: Wanted, head: Bytes.Bytes, time: Step.Time, most: Nat}

# the octets after the head
def server.chunked.total(w: Wanted, t: Step.Time) -> Nat:
  Nat.sub(Step.step.time.octets(t), U32.to_nat(server.wanted.at(w)))

# the reply to a body over its size or with a line too long
def server.chunked.refused(
  sock: Socket,
  w: Wanted,
  head: Bytes.Bytes,
  status: U32
) -> IO(Socket & Taken):
  server.told((sock, Step.Refused{Step.step.refuse.reply(status)}),
    server.wanted.read(w, head))

# the head, and `tail` of a body that is refused as the request's would be,
# read as the follow reads them
def server.chunked.torn(
  sock: Socket,
  w: Wanted,
  head: Bytes.Bytes,
  tail: String,
  t: Step.Time
) -> IO(Socket & Taken):
  server.read.done(sock, [server.wanted.read(w, head) ++ tail], t, 0n)

# nothing more will come, and what that makes of the body
def server.chunked.ended(
  sock: Socket,
  w: Wanted,
  head: Bytes.Bytes,
  out: Bytes.Bytes,
  t: Step.Time,
  v: Held.Verdict
) -> IO(Socket & Taken):
  match v:
    case Held.Refuse{status}:
      server.chunked.refused(sock, w, head, status)
    case Held.Torn{tail}:
      server.chunked.torn(sock, w, head, tail, t)
    case _:
      server.taken(sock, server.wanted.chunked(w, out, None{}))

# nothing more will come: after the last chunk the body is there, its trailer
# section cut off or not
def server.chunked.over(
  sock: Socket,
  +w: Wanted,
  head: Bytes.Bytes,
  f: Chunk.Feed,
  +t: Step.Time,
  +most: Nat
) -> IO(Socket & Taken):
  Chunk.Feed{s, out, _walked, _plain, _stop} = f
  +total = server.chunked.total(w, t)
  server.chunked.ended(sock, w, head, out, t,
    Held.held.chunk.over(s, Step.step.large(most, total), total))

# the octets after the body, kept as they are, when they may be taken as what
# is next (laws/WhatFollowsIsHandedOn.bend)
def server.chunked.left(
  sock: Socket,
  w: Wanted,
  r: Bytes.Bytes & Bytes.Bytes,
  out: Bytes.Bytes,
  keep: Bool
) -> IO(Socket & Taken):
  (_b, rest) = r
  IO.pure(Socket & Taken, (sock, Taken{server.wanted.chunked(w, out,
    Held.held.chunk.left(keep, "")), rest}))

# the whole body is there, ending at `stop` of the piece in hand
def server.chunked.done(
  sock: Socket,
  w: Wanted,
  r: Bytes.Bytes & U32,
  +stop: U32,
  out: Bytes.Bytes,
  keep: Bool
) -> IO(Socket & Taken):
  (b, len) = r
  server.chunked.left(sock, w, Bytes.slice(b, stop, (len - stop : U32)),
    out, keep)

# a piece walked, and what it makes of the body: the request is decided, or
# more of it is received
def server.chunked.judged(
  sock: Socket,
  c: Chunking,
  f: Chunk.Feed,
  piece: Bytes.Bytes,
  v: Held.Verdict,
  keep: Socket -> Chunking -> Chunk.Feed -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  Chunking{w, head, t, most} = c
  Chunk.Feed{s, out, walked, +plain, stop} = f
  match v:
    case Held.Whole{clean}:
      server.chunked.done(sock, w, Bytes.length(piece), stop, out,
        Bool.and(clean, plain))
    case Held.Torn{tail}:
      server.chunked.torn(sock, w, head, tail, t)
    case Held.Refuse{status}:
      server.chunked.refused(sock, w, head, status)
    case _:
      keep(sock)(Chunking{w, head, t, most})(Chunk.Feed{s, out, walked, plain, stop})

def server.chunked.look(
  sock: Socket,
  c: Chunking,
  r: Chunk.Feed & Bytes.Bytes,
  keep: Socket -> Chunking -> Chunk.Feed -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  Chunking{+w, head, +t, +most} = c
  (f, piece) = r
  Chunk.Feed{+s, out, +walked, plain, stop} = f
  +total = server.chunked.total(w, t)
  server.chunked.judged(sock, Chunking{w, head, t, most},
    Chunk.Feed{s, out, walked, plain, stop}, piece,
    Held.held.chunk.see(Step.step.large(most, U32.to_nat(walked)), s,
      Step.step.large(most, total), total), keep)

def server.chunked.some(
  sock: Socket,
  c: Chunking,
  f: Chunk.Feed,
  +n: U32,
  words: Array<U32>,
  closed: Bool,
  keep: Socket -> Chunking -> Chunk.Feed -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  Chunking{w, head, +t, most} = c
  match closed:
    case True{}:
      server.chunked.over(sock, w, head, f, t, most)
    case False{}:
      server.chunked.look(sock,
        Chunking{w, head, Step.step.time.heard(t, U32.to_nat(n)), most},
        Chunk.feed(f, Bytes.Bytes{n, words}, 0), keep)

def server.chunked.failed(
  sock: Socket,
  c: Chunking,
  code: U32,
  why: String
) -> IO(Socket & Taken):
  Chunking{w, head, t, _most} = c
  server.told((sock, Step.step.heard(code, why, t)),
    server.wanted.read(w, head))

def server.chunked.got(
  c: Chunking,
  f: Chunk.Feed,
  r: Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
  keep: Socket -> Chunking -> Chunk.Feed -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  (sock, res) = r
  match res:
    case Fail{(code, why)}:
      server.chunked.failed(sock, c, code, why)
    case Done{(+n, words)}:
      server.chunked.some(sock, c, f, n, words, U32.is_eq(n, 0), keep)

def server.chunked.go(
  +fuel: Nat,
  sock: Socket,
  c: Chunking,
  f: Chunk.Feed
) -> IO(Socket & Taken):
  match fuel:
    case 0n:
      Chunking{w, head, t, most} = c
      server.chunked.over(sock, w, head, f, t, most)
    case 1n+n:
      Chunking{w, head, +t, most} = c
      IO.bind(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
        Socket & Taken,
        server.turn(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
          server.octets.recv(sock, t)),
        r => server.chunked.got(Chunking{w, head, t, most}, f, r,
          s => d => g => server.chunked.go(n, s, d, g)))

def server.chunked.first(
  sock: Socket,
  w: Wanted,
  head: Bytes.Bytes,
  r: Chunk.Feed & Bytes.Bytes,
  +t: Step.Time,
  most: Nat,
  asks: Bool
) -> IO(Socket & Taken):
  (f, b) = r
  server.continue(Taken, sock, t, asks,
    s => server.chunked.look(s, Chunking{w, head, t, most}, (f, b),
      s2 => c => g => server.chunked.go(server.reads(), s2, c, g)))

def server.chunked.if(
  sock: Socket,
  h: Held.Head,
  +i: U32,
  b: Bytes.Bytes,
  +t: Step.Time,
  most: Nat,
  chunked: Bool
) -> IO(Socket & Taken):
  match chunked:
    case False{}:
      server.text.go(sock, Bytes.to_string(b), t, most)
    case True{}:
      +w = {Held.held.want(h, U32.add(i, 4), 1n) : Held.Want}
      server.chunked.first(sock, Lined{w}, Bytes.new(0),
        Chunk.feed(Chunk.Feed{Line.scan.start(), Bytes.new(0), 0, True{}, 0}, b,
          U32.add(i, 4)), t, most,
        Expect.expect.held(w, Step.step.time.octets(t)))

# a body of the length the head gives: refused before any of it is waited for
# when that is over the limit, else received
def server.head.sized(
  sock: Socket,
  +w: Wanted,
  b: Bytes.Bytes,
  +t: Step.Time,
  asks: Bool,
  large: Bool
) -> IO(Socket & Taken):
  match large:
    case True{}:
      server.told((sock, Step.Refused{Step.step.refuse.reply(413)}),
        server.wanted.read(w, Packed.packed.copy(b, 0,
          U32.sub(server.wanted.at(w), 4))))
    case False{}:
      server.continue(Taken, sock, t, asks,
        s => server.octets.from(s, w, b, t))

# a head that ends at `i` of `len` octets, and what comes after it
def server.head.ahead(
  sock: Socket,
  +h: Held.Head,
  +i: U32,
  b: Bytes.Bytes,
  +t: Step.Time,
  a: Held.Ahead,
  +most: Nat
) -> IO(Socket & Taken):
  match a:
    case Held.Alone{}:
      server.head.alone(sock, h, Bytes.slice(b, U32.add(i, 4),
        U32.sub(U32.from_nat(Step.step.time.octets(t)), U32.add(i, 4))))
    case Held.Measured{+size}:
      +w = {Held.held.want(h, U32.add(i, 4), size) : Held.Want}
      server.head.sized(sock, Lined{w}, b, t,
        Expect.expect.held(w, Step.step.time.octets(t)),
        Step.step.large(most, size))
    case Held.Followed{}:
      server.chunked.if(sock, h, i, b, t, most,
        Held.held.chunked(h))

# --- a head that has not ended, kept in its octets ---

# what is kept beside its pieces: the end of their text, the client's time and
# the limit on its body
type Unended is Data:  # noqa: L001 this module holds foreign code, which no law loads
  Unended{tail: String, time: Step.Time, most: Nat}

# the client's time of what is kept
def server.unended.time(u: Unended) -> Step.Time:
  Unended{_tail, time, _most} = u
  time

# the pieces of a head as text, the last one first as they were kept
def server.unended.texts(parts: List<&1, Bytes.Bytes>) -> List<&2, String>:
  match parts:
    case Nil{}:
      []
    case Con{b, rest}:
      Bytes.to_string(b) <> server.unended.texts(rest)

# the octets of a piece that a search for the blank line looks at, at most 3
def server.unended.few(n: U32) -> U32:
  U32.min(n, 3)

# the last octets of a piece of `n`, as text
def server.unended.end(b: Bytes.Bytes, +n: U32) -> Bytes.Bytes & String:
  Packed.packed.text(b, U32.sub(n, server.unended.few(n)),
    server.unended.few(n))

# the lines of a head's text, and what it is refused for
def server.head.lines(
  sock: Socket,
  +i: U32,
  t: Step.Time,
  r: Bytes.Bytes & String,
  most: Nat
) -> IO(Socket & Taken):
  (b, text) = r
  +before = Http.head.open(text)
  +ls = String.lines(before)
  +h = {Held.Head{before, ls, Http.head.fault.quick(before, ls)} : Held.Head}
  server.head.ahead(sock, h, i, b, t, Held.held.ahead.of(h), most)

# the request of a head read in one pass with nothing to wait for
def server.read.alone(
  sock: Socket,
  r: Head.Read,
  s: Bytes.Bytes & Bytes.Bytes
) -> IO(Socket & Taken):
  (b, rest) = s
  +q = {r : Head.Read}
  server.head.told(sock, Head.heard(q, ""), Head.old(q), b, rest)

# a head's octets as text once more, for a reading that keeps it: the pass
# takes the only one, as walking a text that is kept costs more
def server.head.back(b: Bytes.Bytes, i: U32) -> Bytes.Bytes & String:
  Packed.packed.text(b, 0, i)

# a head the pass read, with a length over what one buffer holds: held as
# src/held.bend has it, with nothing it is refused for
# (laws/HeadReadInOnePass.bend)
def server.head.known(
  sock: Socket,
  +i: U32,
  t: Step.Time,
  r: Bytes.Bytes & String,
  a: Held.Ahead,
  most: Nat
) -> IO(Socket & Taken):
  (b, text) = r
  +before = Http.head.open(text)
  +h = {Held.Head{before, String.lines(before), None{}} : Held.Head}
  server.head.ahead(sock, h, i, b, t, a, most)

# a chunked request the pass read, its head's octets kept for an ending that
# is not a whole body
def server.read.chunked(
  sock: Socket,
  r: Head.Read,
  +i: U32,
  +t: Step.Time,
  s: Bytes.Bytes & Bytes.Bytes,
  most: Nat
) -> IO(Socket & Taken):
  (b, head) = s
  +w = {Passed{r, U32.add(i, 4), 1n} : Wanted}
  server.chunked.first(sock, w, head,
    Chunk.feed(Chunk.Feed{Line.scan.start(), Bytes.new(0), 0, True{}, 0}, b,
      U32.add(i, 4)), t, most,
    server.wanted.expect(w, Step.step.time.octets(t)))

# a head the pass read with something to follow: chunks, or a length over what
# one buffer holds, which is left to the reading of its lines
def server.read.followed(
  sock: Socket,
  r: Head.Read,
  +i: U32,
  +t: Step.Time,
  b: Bytes.Bytes,
  most: Nat,
  chunked: Bool
) -> IO(Socket & Taken):
  match chunked:
    case False{}:
      server.head.known(sock, i, t, server.head.back(b, i), Held.Followed{},
        most)
    case True{}:
      server.read.chunked(sock, r, i, t, Bytes.slice(b, 0, i), most)

# what comes after a head read in one pass
def server.read.ahead(
  sock: Socket,
  +r: Head.Read,
  +i: U32,
  +t: Step.Time,
  b: Bytes.Bytes,
  a: Held.Ahead,
  +most: Nat
) -> IO(Socket & Taken):
  match a:
    case Held.Alone{}:
      server.read.alone(sock, r, Bytes.slice(b, U32.add(i, 4),
        U32.sub(U32.from_nat(Step.step.time.octets(t)), U32.add(i, 4))))
    case Held.Measured{+size}:
      +w = {Passed{r, U32.add(i, 4), size} : Wanted}
      server.head.sized(sock, w, b, t,
        server.wanted.expect(w, Step.step.time.octets(t)),
        Step.step.large(most, size))
    case Held.Followed{}:
      server.read.followed(sock, r, i, t, b, most, Head.chunked(r))

# a head read in one pass, when it is a plain one
# (laws/HeadReadInOnePass.bend), else by its lines
def server.head.read(
  sock: Socket,
  +i: U32,
  t: Step.Time,
  b: Bytes.Bytes,
  m: Maybe<&2, Head.Read>,
  most: Nat
) -> IO(Socket & Taken):
  match m:
    case None{}:
      server.head.lines(sock, i, t, server.head.back(b, i), most)
    case Some{+q}:
      server.read.ahead(sock, q, i, t, b, Head.ahead(q), most)

# a head's text, the buffer kept
def server.head.text(
  sock: Socket,
  +i: U32,
  t: Step.Time,
  r: Bytes.Bytes & String,
  most: Nat
) -> IO(Socket & Taken):
  (b, text) = r
  server.head.read(sock, i, t, b, Head.read(Http.head.open(text)), most)

# a head's blank line `i` octets in: the head is read, unless it ends too far in
# (laws/HeadSearchedInItsOctets.bend), when all of it is read as text and
# refused
def server.head.found(
  sock: Socket,
  +i: U32,
  t: Step.Time,
  b: Bytes.Bytes,
  most: Nat,
  past: Bool
) -> IO(Socket & Taken):
  match past:
    case True{}:
      server.text.go(sock, Bytes.to_string(b), t, most)
    case False{}:
      server.head.text(sock, i, t, Packed.packed.text(b, 0, i), most)

# the reply to a head that is over a size this build takes; nothing of it has
# been made text
def server.head.narrow(sock: Socket, status: U32) -> IO(Socket & Taken):
  server.told((sock, Step.Refused{Step.step.narrow.reply(status)}), "")

# go on with `keep`, unless this build refuses a head of these sizes
def server.head.judged(
  sock: Socket,
  r: Maybe<&2, U32>,
  keep: Socket -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  match r:
    case Some{status}:
      server.head.narrow(sock, status)
    case None{}:
      keep(sock)

# the build asked for its sizes, when a head may be over one: `head` octets,
# and `line` of them in its request line
def server.head.judge(
  sock: Socket,
  head: Nat,
  line: Nat,
  asks: Bool,
  keep: Socket -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  match asks:
    case False{}:
      keep(sock)
    case True{}:
      IO.bind(U32, Socket & Taken, Limit.limit.narrow(0),
        n => server.head.judged(sock,
          Step.step.narrow(U32.is_ne(n, 0), head, line), keep))

# a head that ends `i` octets in, its request line ending where `at` says: the
# first CRLF past the one that a client may send before it
def server.head.lined(
  sock: Socket,
  +i: U32,
  +t: Step.Time,
  r: Bytes.Bytes & Maybe<&2, U32>,
  most: Nat
) -> IO(Socket & Taken):
  (b, at) = r
  server.head.judge(sock, U32.to_nat(U32.add(i, 4)),
    U32.to_nat(Maybe.default(&2, U32, at, i)), True{},
    s => server.head.found(s, i, t, b, most,
      Step.step.head.past(U32.to_nat(i))))

# a head's blank line `i` octets in: one that this build may refuse for its size
# is measured first, while it is in its octets
def server.head.gate(
  sock: Socket,
  +i: U32,
  t: Step.Time,
  b: Bytes.Bytes,
  most: Nat,
  asks: Bool
) -> IO(Socket & Taken):
  match asks:
    case False{}:
      server.head.found(sock, i, t, b, most, False{})
    case True{}:
      server.head.lined(sock, i, t, Bytes.find.from(b, "\r\n", 2), most)

# the pieces put together, their head seen to as one that arrived whole is, or
# followed as text when no blank line is in them
def server.unended.ended(
  sock: Socket,
  r: Bytes.Bytes & Maybe<&2, U32>,
  +t: Step.Time,
  most: Nat
) -> IO(Socket & Taken):
  (b, at) = r
  match at:
    case None{}:
      server.head.judge(sock, Step.step.time.octets(t), 0n, True{},
        s => server.text.go(s, Bytes.to_string(b), t, most))
    case Some{+i}:
      server.head.gate(sock, i, t, b, most,
        Step.step.narrow.asks(U32.to_nat(i)))

# a piece that leaves the head open is kept as it came; with any other the
# head has ended, or is too large
def server.unended.judge(
  sock: Socket,
  parts: List<&1, Bytes.Bytes>,
  r: Bytes.Bytes & String,
  u: Unended,
  quiet: Bool,
  keep: Socket -> List<&1, Bytes.Bytes> -> Unended -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  (b, +end) = r
  Unended{+tail, +t, +most} = u
  match quiet:
    case True{}:
      server.head.judge(sock, Step.step.time.octets(t), 0n,
        Nat.is_lt(8192n, Step.step.time.octets(t)),
        s => keep(s)(b <> parts)(
          Unended{Step.step.tail(tail ++ end), t, most}))
    case False{}:
      server.unended.ended(sock,
        Bytes.find(server.octets.join(b <> parts), "\r\n\r\n"), t, most)

# a piece whose first octets and search have been read
def server.unended.looked(
  sock: Socket,
  parts: List<&1, Bytes.Bytes>,
  r: Bytes.Bytes & String,
  found: Bool,
  u: Unended,
  n: U32,
  keep: Socket -> List<&1, Bytes.Bytes> -> Unended -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  (b, head) = r
  Unended{+tail, +t, +most} = u
  server.unended.judge(sock, parts, server.unended.end(b, n),
    Unended{tail, t, most},
    Step.step.open.quiet(tail, head, found, Step.step.time.octets(t)), keep)

# a piece searched for a blank line of its own
def server.unended.searched(
  sock: Socket,
  parts: List<&1, Bytes.Bytes>,
  r: Bytes.Bytes & Maybe<&2, U32>,
  u: Unended,
  +n: U32,
  keep: Socket -> List<&1, Bytes.Bytes> -> Unended -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  (b, at) = r
  server.unended.looked(sock, parts,
    Packed.packed.text(b, 0, server.unended.few(n)), Maybe.is_some(&2, U32, at),
    u, n, keep)

# octets that arrived, or none once the peer has closed
def server.unended.some(
  sock: Socket,
  parts: List<&1, Bytes.Bytes>,
  u: Unended,
  +n: U32,
  words: Array<U32>,
  closed: Bool,
  keep: Socket -> List<&1, Bytes.Bytes> -> Unended -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  Unended{tail, +t, most} = u
  match closed:
    case True{}:
      server.read.done(sock, server.unended.texts(parts), t, most)
    case False{}:
      server.unended.searched(sock, parts,
        Bytes.find(Bytes.Bytes{n, words}, "\r\n\r\n"),
        Unended{tail, Step.step.time.heard(t, U32.to_nat(n)), most}, n, keep)

# a receive's answer, as server.read.got judges it
def server.unended.got(
  parts: List<&1, Bytes.Bytes>,
  u: Unended,
  r: Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
  keep: Socket -> List<&1, Bytes.Bytes> -> Unended -> IO(Socket & Taken)
) -> IO(Socket & Taken):
  (sock, res) = r
  match res:
    case Fail{(code, why)}:
      server.told((sock, Step.step.heard(code, why, server.unended.time(u))),
        Spec.wire.join(server.unended.texts(parts)))
    case Done{(+n, words)}:
      server.unended.some(sock, parts, u, n, words, U32.is_eq(n, 0), keep)

# receive for as long as the head stays open: `parts` are its pieces, the last
# one first
def server.unended.go(
  +fuel: Nat,
  sock: Socket,
  parts: List<&1, Bytes.Bytes>,
  u: Unended
) -> IO(Socket & Taken):
  match fuel:
    case 0n:
      Unended{_tail, t, most} = u
      server.read.done(sock, server.unended.texts(parts), t, most)
    case 1n+f:
      Unended{+tail, +t, +most} = u
      IO.bind(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
        Socket & Taken,
        server.turn(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
          server.octets.recv(sock, t)),
        r => server.unended.got(parts, Unended{tail, t, most}, r,
          s => b => k => server.unended.go(f, s, b, k)))

# a first piece kept, with the end of its text
def server.unended.from(
  sock: Socket,
  r: Bytes.Bytes & String,
  t: Step.Time,
  most: Nat
) -> IO(Socket & Taken):
  (b, end) = r
  server.unended.go(server.reads(), sock, [b], Unended{end, t, most})

# a first piece with no blank line: kept in its octets while it is within a
# head's limit, else read as text
def server.unended.first(
  sock: Socket,
  b: Bytes.Bytes,
  +t: Step.Time,
  most: Nat,
  open: Bool
) -> IO(Socket & Taken):
  match open:
    case False{}:
      server.text.go(sock, Bytes.to_string(b), t, most)
    case True{}:
      server.unended.from(sock,
        server.unended.end(b, U32.from_nat(Step.step.time.octets(t))), t, most)

# where the head ends in the octets that arrived first, when it does
def server.head.at(
  sock: Socket,
  +t: Step.Time,
  r: Bytes.Bytes & Maybe<&2, U32>,
  most: Nat
) -> IO(Socket & Taken):
  (b, at) = r
  match at:
    case None{}:
      server.head.judge(sock, Step.step.time.octets(t), 0n,
        Nat.is_lt(8192n, Step.step.time.octets(t)),
        s => server.unended.first(s, b, t, most,
          Nat.is_lt(Step.step.time.octets(t), Step.step.head.most())))
    case Some{+i}:
      server.head.gate(sock, i, t, b, most,
        Step.step.narrow.asks(U32.to_nat(i)))

# a request whose first octets have arrived, all that `t` counts
def server.begin(
  sock: Socket,
  b: Bytes.Bytes,
  t: Step.Time,
  most: Nat
) -> IO(Socket & Taken):
  server.head.at(sock, t, Bytes.find(b, "\r\n\r\n"), most)

# receive then parse a request nothing of which has arrived
def server.read.first(
  sock: Socket,
  +t: Step.Time,
  most: Nat
) -> IO(Socket & Taken):
  IO.bind(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
    Socket & Taken, server.octets.recv.first(sock, t),
    r => server.octets.got(None{}, [], t, r, s => ps => k =>
      server.begin(s, server.octets.join(ps),
        Step.step.time.heard(t, U32.to_nat(k)), most)))

# a connection's first request (RFC 9112 §3), of a client that gets `wait` ms,
# counted from now, whose body may have `most` octets (0: any number)
def server.read(sock: Socket, wait: Nat, most: Nat) -> IO(Socket & Taken):
  IO.bind(Nat, Socket & Taken, IO.now(),
    now => server.read.first(sock, Step.Time{wait, now, 0n}, most))

# --- writing a reply ---

# after one of a reply's sends: the next, or the lost connection
def server.send.next(
  r: Socket & Step.Got<Unit>,
  more: Socket -> IO(Socket & Step.Got<Unit>)
) -> IO(Socket & Step.Got<Unit>):
  (sock, got) = r
  match got:
    case Step.Dropped{line}:
      IO.pure(Socket & Step.Got<Unit>, (sock, Step.Dropped{line}))
    case Step.Kept{_u}:
      more(sock)

# send a piece cut off a reply, then what is left of it
def server.send.cut(
  sock: Socket,
  wait: Nat,
  r: Bytes.Bytes & Bytes.Bytes,
  more: Socket -> Bytes.Bytes -> IO(Socket & Step.Got<Unit>)
) -> IO(Socket & Step.Got<Unit>):
  (b, piece) = r
  IO.bind(Socket & Step.Got<Unit>, Socket & Step.Got<Unit>,
    server.send.one(sock, wait, piece),
    s => server.send.next(s, k => more(k)(b)))

# send the octets from `at` on, `left` of them, piece by piece; each piece
# has an octet at least, so `fuel` is enough at `left`
def server.send.go(
  fuel: Nat,
  +left: Nat,
  sock: Socket,
  +wait: Nat,
  b: Bytes.Bytes,
  +at: U32
) -> IO(Socket & Step.Got<Unit>):
  match fuel left:
    case 0n _:
      IO.pure(Socket & Step.Got<Unit>, (sock, Step.Kept{Unit{}}))
    case 1n+_f 0n:
      IO.pure(Socket & Step.Got<Unit>, (sock, Step.Kept{Unit{}}))
    case 1n+f 1n+l:
      +n = U32.from_nat(Step.step.piece(Step.step.piece.most(), 1n+l))
      server.send.cut(sock, wait, Bytes.slice(b, at, n), s => c =>
        server.send.go(f, Step.step.piece.rest(Step.step.piece.most(), 1n+l),
          s, wait, c, (at + n : U32)))

# send a reply's octets, whole when one send takes them
def server.send.of(
  sock: Socket,
  +wait: Nat,
  b: Bytes.Bytes,
  +len: Nat,
  long: Bool
) -> IO(Socket & Step.Got<Unit>):
  match long:
    case False{}:
      server.send.one(sock, wait, b)
    case True{}:
      server.send.go(len, len, sock, wait, b, 0)

# send octets, at most step.piece.most() at a time
def server.send(
  sock: Socket,
  wait: Nat,
  b: Bytes.Bytes
) -> IO(Socket & Step.Got<Unit>):
  Bytes.Bytes{+len, buf} = b
  +n = U32.to_nat(len)
  server.send.of(sock, wait, Bytes.Bytes{len, buf}, n,
    Nat.is_lt(Step.step.piece.most(), n))

# send text as its UTF-8 octets
def server.send.text(
  sock: Socket,
  wait: Nat,
  text: String
) -> IO(Socket & Step.Got<Unit>):
  server.send(sock, wait, Spec.wire.octets(text))

# after a reply: go on, or log the line of a lost connection and close it
def server.then(
  r: Socket & Step.Got<Unit>,
  more: Socket -> IO(Unit)
) -> IO(Unit):
  (sock, got) = r
  match got:
    case Step.Dropped{line}:
      server.lose(sock, line)
    case Step.Kept{_u}:
      more(sock)

# --- ending a connection ---

# go on unless the client has closed
def server.linger.some(
  sock: Socket,
  closed: Bool,
  rest: Socket -> IO(Unit)
) -> IO(Unit):
  match closed:
    case True{}:
      Socket.close(sock)
    case False{}:
      server.turn(Unit, rest(sock))

# what it brought: octets, which are dropped, or the end
def server.linger.got(
  r: Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
  rest: Socket -> IO(Unit)
) -> IO(Unit):
  (sock, res) = r
  match res:
    case Fail{why}:
      Socket.close(sock)
    case Done{(+n, words)}:
      server.linger.some(sock, U32.is_eq(n, 0), rest)

# after a connection's last reply: read what the client still sends and throw
# it away, for `ms` at most now, so that closing does not reset the connection
# before the reply is read (laws/ReplyIsNotCut.bend)
def server.linger.recv(
  sock: Socket,
  ms: Nat,
  rest: Socket -> IO(Unit)
) -> IO(Unit):
  match ms:
    case 0n:
      Socket.close(sock)
    case 1n+m:
      IO.bind(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>, Unit,
        W.recv.words(sock, server.max(), U32.from_nat(1n+m)),
        r => server.linger.got(r, rest))

# read a client out, from `since` on
def server.linger(fuel: Nat, sock: Socket, +since: Nat) -> IO(Unit):
  match fuel:
    case 0n:
      Socket.close(sock)
    case 1n+f:
      IO.bind(Nat, Unit, IO.now(), now =>
        server.linger.recv(sock, Step.step.linger.ms(Nat.sub(now, since)),
          s => server.linger(f, s, since)))

# the end of a connection whose last reply has been written: nothing more is
# sent, and what the client still sends is read out (laws/ReplyIsNotCut.bend)
def server.part(sock: Socket) -> IO(Unit):
  IO.bind(Socket, Unit, Shut.socket.shut(sock), s =>
    IO.bind(Nat, Unit, IO.now(),
      now => server.linger(server.reads(), s, now)))

# a connection's end, read out or not
def server.end.with(sock: Socket, lingers: Bool) -> IO(Unit):
  match lingers:
    case True{}:
      server.part(sock)
    case False{}:
      Socket.close(sock)

# an end that may be closed at once, once it is known whether octets of the
# client's wait
def server.end.looked(
  r: Socket & Bool,
  done: Bool,
  short: Bool
) -> IO(Unit):
  (sock, waits) = r
  server.end.with(sock, Step.step.lingers(done, short, waits))

# an end once it is known whether it could be closed at once: only then is the
# socket looked at
def server.end.may(
  sock: Socket,
  done: Bool,
  short: Bool,
  lingers: Bool
) -> IO(Unit):
  match lingers:
    case True{}:
      server.part(sock)
    case False{}:
      IO.bind(Socket & Bool, Unit, Shut.socket.waits(sock),
        r => server.end.looked(r, done, short))

# the end of a connection after a handler's reply: of a client that has said
# it sends no more (`done`), after a `short` one (laws/ReplyIsNotCut.bend)
def server.end(sock: Socket, known: Bool & Bool) -> IO(Unit):
  (+done, +short) = known
  server.end.may(sock, done, short, Step.step.lingers(done, short, False{}))

# a reply of the server's own, a refusal or a 408, shaped for the request's
# method (laws/HeadAndNoContentHaveNoBody.bend), then the connection's end
def server.refuse(
  sock: Socket,
  wait: Nat,
  method: String,
  reply: Http.Reply
) -> IO(Unit):
  IO.bind(Socket & Step.Got<Unit>, Unit,
    server.send.text(sock, wait, Step.step.answer.sent(method, reply)),
    r => server.then(r, s => server.part(s)))

# an octets reply once its length is known: its head, then its octets unless
# it is bare (laws/ReplyHeadFramesBody.bend,
# laws/BareRepliesWriteHeadOnly.bend)
def server.octets.go(
  sock: Socket,
  wait: Nat,
  on: Bool,
  +status: U32,
  headers: List<&2, Http.Header>,
  r: Bytes.Bytes & U32,
  +shape: Step.Shape,
  said: Bool
) -> IO(Socket & Step.Got<Unit>):
  (b, +n) = r
  match shape:
    case Step.Whole{}:
      server.send(sock, wait, Bytes.append(Bytes.from_string(
        Step.step.octets.head.said(on, status, headers, U32.to_nat(n), said)),
        b))
    case _:
      server.send.text(sock, wait,
        Step.step.bare.head(on, shape, status, headers, U32.to_nat(n)))

# the most chunks one streamed reply writes
def server.chunks() -> Nat:
  4294967295n

# one chunk the channel gave: framed and sent, or skipped when empty
def server.chunk.put(
  sock: Socket,
  wait: Nat,
  old: Bool,
  c: Http.Chunk,
  b: Bytes.Bytes,
  more: Socket -> IO(Socket & Step.Got<Unit>)
) -> IO(Socket & Step.Got<Unit>):
  match c:
    case Http.NoChunk{}:
      more(sock)
    case Http.Chunk{line}:
      IO.bind(Socket & Step.Got<Unit>, Socket & Step.Got<Unit>,
        server.send(sock, wait, Bytes.append(Bytes.append(Bytes.from_string(line), b),
          Bytes.from_string(Step.step.chunk.after(old)))),
        r => server.send.next(r, more))

# a chunk with its length known
def server.chunk.sized(
  sock: Socket,
  wait: Nat,
  r: Bytes.Bytes & U32,
  +old: Bool,
  more: Socket -> IO(Socket & Step.Got<Unit>)
) -> IO(Socket & Step.Got<Unit>):
  (b, +n) = r
  server.chunk.put(sock, wait, old, Step.step.chunk.frame(old, n), b, more)

# the end of a streamed body: the last chunk, or nothing more when the close
# is to say it
def server.chunk.end(
  sock: Socket,
  wait: Nat,
  last: Maybe<&2, String>
) -> IO(Socket & Step.Got<Unit>):
  match last:
    case None{}:
      IO.pure(Socket & Step.Got<Unit>, (sock, Step.Kept{Unit{}}))
    case Some{text}:
      server.send.text(sock, wait, text)

# what the channel gave: a chunk, or its close, which ends the body
def server.chunk.got(
  sock: Socket,
  wait: Nat,
  m: Maybe<&1, Bytes.Bytes>,
  +old: Bool,
  more: Socket -> IO(Socket & Step.Got<Unit>)
) -> IO(Socket & Step.Got<Unit>):
  match m:
    case None{}:
      server.chunk.end(sock, wait, Step.step.chunk.last(old))
    case Some{b}:
      server.chunk.sized(sock, wait, Bytes.length(b), old, more)

# every chunk the channel gives, until it is closed
def server.stream.go(
  fuel: Nat,
  sock: Socket,
  +wait: Nat,
  +ch: Chan(Bytes.Bytes),
  +old: Bool
) -> IO(Socket & Step.Got<Unit>):
  match fuel:
    case 0n:
      server.chunk.end(sock, wait, Step.step.chunk.last(old))
    case 1n+f:
      IO.bind(Maybe<&1, Bytes.Bytes>, Socket & Step.Got<Unit>,
        Chan.recv(Bytes.Bytes, ch),
        m => server.chunk.got(sock, wait, m, old,
          s => server.stream.go(f, s, wait, ch, old)))

# a streamed reply after its head: its chunks, or nothing when it is bare
def server.stream.body(
  sock: Socket,
  wait: Nat,
  +ch: Chan(Bytes.Bytes),
  bare: Bool,
  old: Bool
) -> IO(Socket & Step.Got<Unit>):
  match bare:
    case True{}:
      IO.bind(Unit, Socket & Step.Got<Unit>, Chan.close(Bytes.Bytes, ch),
        _u => IO.pure(Socket & Step.Got<Unit>, (sock, Step.Kept{Unit{}})))
    case False{}:
      server.stream.go(server.chunks(), sock, wait, ch, old)

# after a streamed reply's last send: a lost connection closes the channel, so
# the handler's next chunk is refused (`Chan.send` answers `Fail`) and it can
# stop. Left open, a full channel would hold the handler's fork and its chunks
# for good.
def server.stream.over(
  +ch: Chan(Bytes.Bytes),
  r: Socket & Step.Got<Unit>
) -> IO(Socket & Step.Got<Unit>):
  (sock, got) = r
  match got:
    case Step.Kept{u}:
      IO.pure(Socket & Step.Got<Unit>, (sock, Step.Kept{u}))
    case Step.Dropped{line}:
      IO.bind(Unit, Socket & Step.Got<Unit>, Chan.close(Bytes.Bytes, ch),
        _u => IO.pure(Socket & Step.Got<Unit>, (sock, Step.Dropped{line})))

# --- whether the connection goes on ---

# what a channel answered at once
def server.now(-A: Type, -B: Type, p: Poll<&1, &1, A, B>) -> Bool:
  match p:
    case Ready{_a}:
      True{}
    case Wait{_b}:
      False{}

# whether the loop takes no more connections and waits for those it has: then
# the channel it kept open is closed
def server.closing(+open: Chan(Unit), tracked: Bool) -> IO(Bool):
  match tracked:
    case False{}:
      Stop.stop.asked()
    case True{}:
      IO.bind(Poll<&1, &1, Maybe<&1, Unit>, Unit>, Bool,
        Chan.try_recv(Unit, open, 0),
        p => IO.pure(Bool, server.now(Maybe<&1, Unit>, Unit, p)))

# whether every slot is taken, once one was asked for: one that was given goes
# back
def server.full.on(+slots: Chan(Unit), given: Bool) -> IO(Bool):
  match given:
    case False{}:
      IO.pure(Bool, True{})
    case True{}:
      IO.bind(Maybe<&1, Unit>, Bool, Chan.recv(Unit, slots),
        _m => IO.pure(Bool, False{}))

# whether every slot is taken
def server.full(+slots: Chan(Unit), limited: Bool) -> IO(Bool):
  match limited:
    case False{}:
      IO.pure(Bool, False{})
    case True{}:
      IO.bind(Poll<&1, &1, Result<&1, &1, Unit, Unit>, Unit>, Bool,
        Chan.try_send(Unit, slots, Unit{}, 0),
        p => server.full.on(slots,
          server.now(Result<&1, &1, Unit, Unit>, Unit, p)))

# whether a connection that could go on ends instead
# (laws/ConnectionsMakeRoom.bend)
def server.leaves(+pool: Step.Pool) -> IO(Bool):
  Step.Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  IO.bind(Bool, Bool, server.closing(open, tracked),
    c => IO.bind(Bool, Bool, server.full(slots, limited),
      f => IO.pure(Bool, Step.step.leaves.idle(idle, Step.step.leaves(c, f)))))

# what comes after a reply, just before it is written
def server.settle(+pool: Step.Pool, n: Next.Next) -> IO(Next.Next):
  match n:
    case Next.Ends{}:
      IO.pure(Next.Next, Next.Ends{})
    case Next.Goes{+old, +left}:
      IO.bind(Bool, Next.Next, server.leaves(pool),
        l => IO.pure(Next.Next, Next.next.unless(l, Next.Goes{old, left})))

# after a reply: end the connection, or read the next request, which starts
# with what is left
def server.after(
  sock: Socket,
  n: Next.Next,
  quiet: Unit -> Bool & Bool,
  more: Socket -> String -> IO(Unit)
) -> IO(Unit):
  match n:
    case Next.Ends{}:
      server.end(sock, quiet(Unit{}))
    case Next.Goes{_old, left}:
      more(sock)(left)

# write a reply, whose head says whether the connection goes on, and then do
# what it said
def server.reply.with(
  sock: Socket,
  +n: Next.Next,
  quiet: Unit -> Bool & Bool,
  write: Socket -> Bool -> IO(Socket & Step.Got<Unit>),
  more: Socket -> String -> IO(Unit)
) -> IO(Unit):
  IO.bind(Socket & Step.Got<Unit>, Unit, write(sock)(Next.next.on(n)),
    r => server.then(r, s => server.after(s, n, quiet, more)))

# the same for a streamed reply
def server.reply.stream(
  sock: Socket,
  +pool: Step.Pool,
  client: Step.Client,
  after: Next.Next,
  +status: U32,
  +headers: List<&2, Http.Header>,
  +chunks: Chan(Bytes.Bytes),
  more: Socket -> String -> IO(Unit)
) -> IO(Unit):
  Step.Client{method, +old} = client
  +wait = Step.step.pool.wait(pool)
  +shape = Step.step.shape(method, status)
  +bare = Step.step.shape.bare(shape)
  IO.bind(Next.Next, Unit, server.settle(pool,
    Next.next.reply(after, bare, True{}, status, headers)),
    m => server.reply.with(sock, m, _u => (False{}, False{}), s => on =>
      IO.bind(Socket & Step.Got<Unit>, Socket & Step.Got<Unit>,
        IO.bind(Socket & Step.Got<Unit>, Socket & Step.Got<Unit>,
          server.send.text(s, wait,
            Step.step.stream.sent(old, on, status, headers)),
          r => server.send.next(r,
            k => server.stream.body(k, wait, chunks, bare, old))),
        r => server.stream.over(chunks, r)), more))

# write a text reply, once step.short.known has said what it knows of its body
def server.reply.sized(
  sock: Socket,
  done: Unit -> Bool,
  known: Next.Next & (String & Bool),
  write: Socket -> String -> Bool -> IO(Socket & Step.Got<Unit>),
  more: Socket -> String -> IO(Unit)
) -> IO(Unit):
  (n, sized) = known
  (body, short) = sized
  server.reply.with(sock, n, _u => (done(Unit{}), short),
    s => write(s)(body), more)

# a handler's answer, shaped for the request's method
# (laws/HeadAndNoContentHaveNoBody.bend, laws/ReplyHeadFramesBody.bend,
# laws/StreamedRepliesAreChunked.bend, laws/BareRepliesWriteHeadOnly.bend,
# laws/ReplyEndsWhereItSays.bend). Whether a text body is short is found
# before the send, as a closure holding the body would keep it until the reply
# is written, and only when the connection ends (step.short.known)
def server.reply(
  sock: Socket,
  +pool: Step.Pool,
  +client: Step.Client,
  after: Next.Next,
  done: Unit -> Bool,
  a: Answer,
  more: Socket -> String -> IO(Unit)
) -> IO(Unit):
  Step.Client{method, +old} = client
  match a:
    case TextReply{+status, +headers, +body}:
      +wait = Step.step.pool.wait(pool)
      +shape = Step.step.shape(method, status)
      +bare = Step.step.shape.bare(shape)
      +said = Next.next.says(headers)
      IO.bind(Next.Next, Unit, server.settle(pool,
        Next.next.reply.said(after, bare, False{}, status, headers, said)),
        m => server.reply.sized(sock, done, Step.step.short.known(m, body),
          s => text => on => server.send.text(s, wait,
          Step.step.text.sent.said(on, shape, status, headers, text,
            said)), more))
    case OctetsReply{+status, +headers, bytes}:
      Bytes.Bytes{+n, words} = bytes
      +wait = Step.step.pool.wait(pool)
      +shape = Step.step.shape(method, status)
      +bare = Step.step.shape.bare(shape)
      +said = Next.next.says(headers)
      IO.bind(Next.Next, Unit, server.settle(pool,
        Next.next.reply.said(after, bare, False{}, status, headers, said)),
        m => server.reply.with(sock, m,
          _u => (done(Unit{}), U32.is_lt(n, 65536)),
          s => on => server.octets.go(s, wait, on, status, headers,
            Bytes.length(Bytes.Bytes{n, words}), shape, said), more))
    case StreamReply{+status, +headers, +chunks}:
      server.reply.stream(sock, pool, client, after, status, headers, chunks,
        more)

# --- one connection ---

# a request with its body's octets as the handler of an octets serve gets it
def server.raw(req: Http.Request, bytes: Bytes.Bytes) -> Raw:
  match req:
    case Http.Bad{why}:
      Raw{"", "", [], bytes}
    case Http.Request{method, target, headers, _body}:
      Raw{method, target, headers, bytes}

# answer now, or call the handler, for a request as it arrived: step.bend
# decides which
# (laws/BadRequestAnswers400.bend, laws/HandlerGetsRequestText.bend,
# laws/WithServesGetOctetsAndContext.bend). Of the request only its fields are
# held on to while the handler has it, as step.done reads nothing else of it
# (laws/ReplyIsNotCut.bend)
def server.step(
  call: Raw -> IO(Answer),
  sock: Socket,
  +pool: Step.Pool,
  +client: Step.Client,
  body: Bytes.Bytes,
  after: Next.Next,
  step: Step.Step,
  more: Socket -> String -> IO(Unit)
) -> IO(Unit):
  match step:
    case Step.Answer{reply}:
      server.refuse(sock, Step.step.pool.wait(pool),
        Step.step.client.method(client), reply)
    case Step.Call{Http.Bad{why}}:
      IO.bind(Answer, Unit, call(server.raw(Http.Bad{why}, body)),
        a => server.reply(sock, pool, client, after, _u => False{}, a, more))
    case Step.Call{Http.Request{method, target, +headers, text}}:
      IO.bind(Answer, Unit,
        call(server.raw(Http.Request{method, target, headers, text}, body)),
        a => server.reply(sock, pool, client, after,
          _u => Step.step.done(Step.step.client.old(client),
            Http.Request{"", "", headers, ""}), a, more))

# after the read: a request to step, its body beside it or, read as text, in
# it; a lost connection, a client out of time, or a connection that was idle
# for too long
def server.conn.got(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  +ctx: C,
  +pool: Step.Pool,
  r: Socket & Taken,
  more: Socket -> String -> Bytes.Bytes -> IO(Unit)
) -> IO(Unit):
  (sock, taken) = r
  Taken{held, rest} = taken
  match held:
    case Held.Held{+req, body, after, old, line}:
      server.step(handle(ctx), sock, pool,
        Step.Client{Step.step.method.asked(req, line), old}, body, after,
        Step.step.of.adorned(~adorn, "", Step.step.text.quick(req)),
        s => l => more(s)(l)(rest))
    case Held.Told{Step.Asked{+req, after}, old, seen, line}:
      server.step(handle(ctx), sock, pool,
        Step.Client{Step.step.method.asked(req, line), old},
        Bytes.from_string(Step.step.octets(req)), after,
        Step.step.of.adorned(~adorn, seen,
          Step.step.text.quick(Held.held.bare(req))),
        s => l => more(s)(l)(rest))
    case Held.Told{Step.Failed{line}, _old, _seen, _line}:
      server.lose(sock, line)
    case Held.Told{Step.Late{reply}, _old, +seen, _line}:
      server.refuse(sock, Step.step.pool.wait(pool),
        Step.step.method.text(seen), Step.step.adorn(~adorn, seen, reply))
    case Held.Told{Step.Refused{reply}, _old, +seen, _line}:
      server.refuse(sock, Step.step.pool.wait(pool),
        Step.step.method.text(seen), Step.step.adorn(~adorn, seen, reply))
    case Held.Told{Step.Over{}, _old, _seen, _line}:
      Socket.close(sock)

# what an idle connection's receive brought when it is no octets: a deadline
# that passed with nothing there is `rest`'s
def server.idle.on(
  sock: Socket,
  w: Step.Woke,
  rest: Socket -> IO(Socket & Maybe<&1, Bytes.Bytes>)
) -> IO(Socket & Maybe<&1, Bytes.Bytes>):
  match w:
    case Step.Still{}:
      rest(sock)
    case Step.Begun{_text}:
      IO.pure(Socket & Maybe<&1, Bytes.Bytes>, (sock, None{}))
    case Step.Gone{}:
      IO.pure(Socket & Maybe<&1, Bytes.Bytes>, (sock, None{}))

# octets that arrived, or none once the peer has closed
def server.idle.some(
  sock: Socket,
  b: Bytes.Bytes,
  closed: Bool,
  rest: Socket -> IO(Socket & Maybe<&1, Bytes.Bytes>)
) -> IO(Socket & Maybe<&1, Bytes.Bytes>):
  match closed:
    case True{}:
      server.idle.on(sock, Step.step.woke(Done{""}), rest)
    case False{}:
      IO.pure(Socket & Maybe<&1, Bytes.Bytes>, (sock, Some{b}))

# the same, from the receive's answer
def server.idle.got(
  r: Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
  rest: Socket -> IO(Socket & Maybe<&1, Bytes.Bytes>)
) -> IO(Socket & Maybe<&1, Bytes.Bytes>):
  (sock, res) = r
  match res:
    case Fail{why}:
      server.idle.on(sock, Step.step.woke(Fail{why}), rest)
    case Done{(+n, words)}:
      server.idle.some(sock, Bytes.Bytes{n, words}, U32.is_eq(n, 0), rest)

# wait for an idle connection's next request, unless its time is over
def server.idle.recv(
  sock: Socket,
  ms: Nat,
  rest: Socket -> IO(Socket & Maybe<&1, Bytes.Bytes>)
) -> IO(Socket & Maybe<&1, Bytes.Bytes>):
  match ms:
    case 0n:
      IO.pure(Socket & Maybe<&1, Bytes.Bytes>, (sock, None{}))
    case 1n+m:
      IO.bind(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>,
        Socket & Maybe<&1, Bytes.Bytes>,
        Stop.stop.recv(sock, server.max(), U32.from_nat(1n+m)),
        r => server.idle.got(r, rest))

# an idle connection that nothing has come over yet: it waits on, unless it
# is to leave
def server.idle.stay(
  sock: Socket,
  leaves: Bool,
  rest: Socket -> IO(Socket & Maybe<&1, Bytes.Bytes>)
) -> IO(Socket & Maybe<&1, Bytes.Bytes>):
  match leaves:
    case True{}:
      IO.pure(Socket & Maybe<&1, Bytes.Bytes>, (sock, None{}))
    case False{}:
      rest(sock)

# wait for the first of the next request on a connection that has been idle
# for `spent` ms (laws/IdleConnectionIsClosed.bend)
def server.idle.go(
  fuel: Nat,
  sock: Socket,
  +pool: Step.Pool,
  +spent: Nat
) -> IO(Socket & Maybe<&1, Bytes.Bytes>):
  match fuel:
    case 0n:
      IO.pure(Socket & Maybe<&1, Bytes.Bytes>, (sock, None{}))
    case 1n+f:
      +ms = Step.step.idle.ms(Step.step.pool.idle(pool), Step.step.idle.look(),
        Step.step.pool.asks(pool), spent)
      server.idle.recv(sock, ms, s =>
        IO.bind(Bool, Socket & Maybe<&1, Bytes.Bytes>, server.leaves(pool),
          l => server.idle.stay(s, l,
            k => server.idle.go(f, k, pool, Nat.add(ms, spent)))))

# the next request, once its first octets are there, of a client that gets
# `wait` ms, counted from now; or an idle connection that is over
def server.woke(
  wait: Nat,
  r: Socket & Maybe<&1, Bytes.Bytes>,
  most: Nat
) -> IO(Socket & Taken):
  (sock, m) = r
  match m:
    case None{}:
      server.told((sock, Step.Over{}), "")
    case Some{Bytes.Bytes{+n, words}}:
      IO.bind(Nat, Socket & Taken, IO.now(),
        now => server.begin(sock, Bytes.Bytes{n, words},
          Step.Time{wait, now, U32.to_nat(n)}, most))

# what has arrived of the next request: the octets kept beside the last one,
# or, with none kept, those of the text it said was left, of which each
# character is one
def server.waiting(
  left: String,
  rest: Bytes.Bytes,
  none: Bool
) -> Bytes.Bytes:
  match none:
    case True{}:
      rest
    case False{}:
      Bytes.from_string(left)

# the next request on a connection, some of which has arrived or none. The
# other forks have their turn first (server.turn), whether or not some has: a
# client that sends one request on the heels of another would keep them
# waiting otherwise.
def server.next.of(
  sock: Socket,
  +pool: Step.Pool,
  r: Bytes.Bytes & U32,
  none: Bool
) -> IO(Socket & Taken):
  (b, +n) = r
  match none:
    case False{}:
      server.turn(Socket & Taken,
        IO.bind(Nat, Socket & Taken, IO.now(),
          now => server.begin(sock, b,
            Step.step.time.heard(
              Step.Time{Step.step.pool.wait(pool), now, 0n}, U32.to_nat(n)),
            Step.step.pool.most(pool))))
    case True{}:
      server.turn(Socket & Taken,
        IO.bind(Socket & Maybe<&1, Bytes.Bytes>, Socket & Taken,
          server.idle.go(Step.step.pool.idle(pool), sock, pool, 0n),
          r => server.woke(Step.step.pool.wait(pool), r,
            Step.step.pool.most(pool))))

# the same, its octets counted
def server.next.counted(
  sock: Socket,
  +pool: Step.Pool,
  r: Bytes.Bytes & U32
) -> IO(Socket & Taken):
  (b, +n) = r
  server.next.of(sock, pool, (b, n), U32.is_eq(n, 0))

# the next request on a connection, after one that left `left` or `rest`
def server.next(
  sock: Socket,
  +pool: Step.Pool,
  +left: String,
  rest: Bytes.Bytes
) -> IO(Socket & Taken):
  server.next.counted(sock, pool,
    Bytes.length(server.waiting(left, rest, String.is_empty(left))))

# a connection's requests, one after another, from one the server has heard
def server.conn.go(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  +ctx: C,
  fuel: Nat,
  +pool: Step.Pool,
  r: Socket & Taken
) -> IO(Unit):
  match fuel:
    case 0n:
      (sock, _heard) = r
      Socket.close(sock)
    case 1n+f:
      server.conn.got(~C, handle, adorn, ctx, pool, r, s => l => rest =>
        IO.bind(Socket & Taken, Unit, server.next(s, pool, l, rest),
          q => server.conn.go(~C, handle, adorn, ctx, f, pool, q)))

# one connection of a loop, whose sends leave at once (src/nodelay.bend):
# read, decide, maybe handle, write, and again until it ends, with a client
# that gets the pool's `wait` ms for each request
def server.conn.of(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  +ctx: C,
  sock: Socket,
  +pool: Step.Pool
) -> IO(Unit):
  IO.bind(Socket, Unit, Sock.socket.nodelay(sock), s =>
    IO.bind(Socket & Taken, Unit,
      server.read(s, Step.step.pool.wait(pool), Step.step.pool.most(pool)),
      r => server.conn.go(~C, handle, adorn, ctx, server.requests(), pool, r)))

# a pool with the idle time the program named, its own when it named none
def server.idling(+pool: Step.Pool) -> IO(Step.Pool):
  IO.bind(U32, Step.Pool,
    Idle.idle.most(U32.from_nat(Step.step.pool.idle(pool))),
    ms => IO.pure(Step.Pool, Step.step.pool.idling(pool, ms)))

# a connection its caller accepted, served until it ends, with a client that
# gets `wait` ms for each request (0: no limit), by a handler of octets
def server.conn.octets(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  +ctx: C,
  sock: Socket,
  wait: Nat
) -> IO(Unit):
  do IO<Unit>:
    +open : Chan(Unit) <- Chan.new(Unit, 1)
    +pool : Step.Pool <- server.idling(Step.step.pool.alone(open, wait))
    server.conn.of(~C, handle, Step.step.as.is, ctx, sock, pool)

# a request as text, its body too (laws/HeldBodyIsItsText.bend)
def server.req.of(
  method: String,
  target: String,
  headers: List<&2, Http.Header>,
  r: Bytes.Bytes & String
) -> Req:
  (bytes, body) = r
  Req{method, target, headers, body, bytes}

def server.req(raw: Raw) -> Req:
  Raw{method, target, headers, bytes} = raw
  server.req.of(method, target, headers, Held.held.text(bytes))

# a handler of text as one of octets
def server.textual(
  ~C: Data,
  ~handle: C -> Req -> IO(Answer),
  +ctx: C,
  raw: Raw
) -> IO(Answer):
  handle(ctx)(server.req(raw))

# the same, by a handler of text
def server.conn(
  ~C: Data,
  ~handle: C -> Req -> IO(Answer),
  +ctx: C,
  sock: Socket,
  wait: Nat
) -> IO(Unit):
  server.conn.octets(~C, ~(c => r => server.textual(~C, handle, c, r)), ctx,
    sock, wait)

# --- the accept loop ---

# give a slot back
def server.slot.give(+slots: Chan(Unit), limited: Bool) -> IO(Unit):
  match limited:
    case True{}:
      IO.bind(Maybe<&1, Unit>, Unit, Chan.recv(Unit, slots),
        _m => IO.pure(Unit, Unit{}))
    case False{}:
      IO.pure(Unit, Unit{})

# take a slot, waiting while every one is taken
def server.slot.take(+slots: Chan(Unit), limited: Bool) -> IO(Unit):
  match limited:
    case True{}:
      IO.bind(Result<&1, &1, Unit, Unit>, Unit, Chan.send(Unit, slots, Unit{}),
        _r => IO.pure(Unit, Unit{}))
    case False{}:
      IO.pure(Unit, Unit{})

# say on `done` that something is over
def server.done.say(+done: Chan(Unit)) -> IO(Unit):
  IO.bind(Result<&1, &1, Unit, Unit>, Unit, Chan.send(Unit, done, Unit{}),
    _r => IO.pure(Unit, Unit{}))

# say a fork is done, when the serve waits for its forks
def server.done(+done: Chan(Unit), tracked: Bool) -> IO(Unit):
  match tracked:
    case True{}:
      IO.bind(Result<&1, &1, Unit, Unit>, Unit, Chan.send(Unit, done, Unit{}),
        _r => IO.pure(Unit, Unit{}))
    case False{}:
      Stop.stop.leave()

# a connection's fork: serve it, give its slot back, and say it is done
def server.fork.body(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  +ctx: C,
  sock: Socket,
  +pool: Step.Pool
) -> IO(Unit):
  Step.Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  IO.bind(Unit, Unit, server.conn.of(~C, handle, adorn, ctx, sock, pool),
    _u => IO.bind(Unit, Unit, server.slot.give(slots, limited),
      _v => server.done(done, tracked)))

# serve an accepted connection on its own fork, a slot taken first
def server.fork(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  +ctx: C,
  sock: Socket,
  +pool: Step.Pool
) -> IO(Unit):
  Step.Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  IO.bind(Unit, Unit, server.slot.take(slots, limited),
    _u => IO.spawn(Unit, server.fork.body(~C, handle, adorn, ctx, sock, pool)))

# wait for n forks to say they are done
def server.join(n: Nat, +done: Chan(Unit)) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      IO.bind(Maybe<&1, Unit>, Unit, Chan.recv(Unit, done),
        _m => server.join(p, done))

# tell the connections that no other comes after this one, when it is the
# last: each of them ends with its next reply, or when it has been idle for
# step.idle.look() ms
def server.last(+open: Chan(Unit), last: Bool) -> IO(Unit):
  match last:
    case True{}:
      Chan.close(Unit, open)
    case False{}:
      IO.pure(Unit, Unit{})

# what an accept brought, for the loop: `took` serves a connection, which may
# be the `last`, and goes on with one connection fewer, `idle` accepts again,
# `missed` logs, pauses and goes on with one fewer (a failed accept counts
# toward the limit)
def server.loop.got(
  +pool: Step.Pool,
  last: Bool,
  r: Listener & Step.Accept<Socket>,
  fork: Socket -> IO(Unit),
  took: Listener -> IO(Unit),
  idle: Listener -> IO(Unit),
  missed: Listener -> IO(Unit)
) -> IO(Unit):
  (lst, got) = r
  match got:
    case Step.Took{sock}:
      IO.bind(Unit, Unit, server.last(Step.step.pool.open(pool), last), _u =>
        IO.bind(Unit, Unit, fork(sock), _v => took(lst)))
    case Step.Idle{}:
      idle(lst)
    case Step.Missed{line}:
      IO.bind(Unit, Unit, Log.log.err(line), _u =>
        IO.bind(Unit, Unit, IO.sleep(server.pause()), _v => missed(lst)))

# no more connections: wait for those there are to end
def server.loop.end(
  forks: Nat,
  +pool: Step.Pool,
  listener: Listener
) -> IO(Unit):
  IO.bind(Unit, Unit, Listener.close(listener), _u =>
    IO.bind(Unit, Unit, server.last(Step.step.pool.open(pool), True{}),
      _v => server.join(forks, Step.step.pool.done(pool))))

# the limited accept loop: `fuel` connections left, `idles` idle accepts in
# a row left, `forks` forked so far; its pool is tracked, so the loop joins
# its forks on `done` before it returns
def server.loop.go(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  +ctx: C,
  fuel: Nat,
  idles: Nat,
  +forks: Nat,
  +pool: Step.Pool,
  listener: Listener
) -> IO(Unit):
  match fuel idles:
    case 0n _:
      server.loop.end(forks, pool, listener)
    case 1n+_f 0n:
      server.loop.end(forks, pool, listener)
    case 1n+f0 1n+i:
      +f = f0
      IO.bind(Listener & Step.Accept<Socket>, Unit, server.accept(listener),
        r => server.loop.got(pool, Nat.is_eq(f, 0n), r,
          sock => server.fork(~C, handle, adorn, ctx, sock, pool),
          l => server.loop.go(~C, handle, adorn, ctx, f, server.idles(), 1n+forks,
            pool, l),
          l => server.loop.go(~C, handle, adorn, ctx, 1n+f, i, forks, pool, l),
          l => server.loop.go(~C, handle, adorn, ctx, f, server.idles(), forks, pool,
            l)))

# the slots a concurrency limit allows (max 0: no limit)
def server.slots(+max: U32) -> IO(Chan(Unit)):
  Chan.new(Unit, Bool.pick(U32, U32.is_eq(max, 0), 1, max))

# server.serve_octets, with `adorn` given every
# reply the server writes itself
# (400, 408, 413, 431; laws/OwnRepliesAdorned.bend)
# listen and serve up to `limit` connections, each on its own fork, at most
# `max` at once (0: no limit), with a context value for a
# handler of octets, giving a client `wait` ms and 2 ms for each octet (0: no limit); returns once every
# fork is done (trusted above)
def server.serve_octets_adorned(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  +ctx: C,
  host: String,
  port: U32,
  limit: U32,
  +max: U32,
  wait: U32
) -> IO(Unit):
  do IO<Unit>:
    lst : Listener <- server.listen(host, port)
    +slots : Chan(Unit) <- server.slots(max)
    +done : Chan(Unit) <- Chan.new(Unit, 1024)
    +open : Chan(Unit) <- Chan.new(Unit, 1)
    +pool : Step.Pool <- server.idling(
      Step.step.pool(slots, max, done, True{}, wait, open))
    server.loop.go(~C, handle, adorn, ctx, U32.to_nat(limit), server.idles(), 0n,
      pool, lst)

# the same, the server's replies as it makes them
def server.serve_octets(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ctx: C,
  host: String,
  port: U32,
  limit: U32,
  max: U32,
  wait: U32
) -> IO(Unit):
  server.serve_octets_adorned(~C, handle, Step.step.as.is, ctx, host, port,
    limit, max, wait)

# the same, with a handler of text
def server.serve_opts(
  ~C: Data,
  ~handle: C -> Req -> IO(Answer),
  ctx: C,
  host: String,
  port: U32,
  limit: U32,
  max: U32,
  wait: U32
) -> IO(Unit):
  server.serve_octets(~C, ~(c => r => server.textual(~C, handle, c, r)), ctx,
    host, port, limit, max, wait)

# the same, giving a client server.client.ms()
def server.serve_io_with(
  ~C: Data,
  ~handle: C -> Req -> IO(Answer),
  ctx: C,
  host: String,
  port: U32,
  limit: U32,
  max: U32
) -> IO(Unit):
  server.serve_opts(~C, handle, ctx, host, port, limit, max, server.client.ms())

# a pure handler as an IO one
def server.lift.with(
  ~C: Data,
  ~handle: C -> Req -> Answer,
  +ctx: C,
  req: Req
) -> IO(Answer):
  IO.pure(Answer, handle(ctx)(req))

# listen and serve with a pure handler and a context value
def server.serve_with(
  ~C: Data,
  ~handle: C -> Req -> Answer,
  +ctx: C,
  host: String,
  port: U32,
  limit: U32,
  max: U32
) -> IO(Unit):
  server.serve_io_with(~C, ~(c => r => server.lift.with(~C, handle, c, r)), ctx,
    host, port, limit, max)

# a stop under way: cut what step.bend says, until nothing is left
@unsafe def server.stop.go(
  +limit: U32,
  +stage: Step.Stage,
  h: Step.Halt
) -> IO(Unit):
  match h:
    case Step.Halted{}:
      IO.pure(Unit, Unit{})
    case Step.Waits{ms}:
      server.stop.wait(limit, stage, ms)
    case Step.CutsIdle{}:
      IO.bind(Unit, Unit, Stop.stop.cut(False{}),
        _u => server.stop.wait(limit, Step.step.stop.then(stage), 0))
    case Step.CutsAll{}:
      IO.bind(Unit, Unit, Stop.stop.cut(True{}),
        _u => server.stop.wait(limit, Step.step.stop.then(stage), 0))

# wait, then decide again
@unsafe def server.stop.wait(
  +limit: U32,
  +stage: Step.Stage,
  ms: U32
) -> IO(Unit):
  IO.bind(U32 & U32, Unit, Stop.stop.wait(ms),
    r => server.stop.woke(limit, stage, r))

# what a wait brought
@unsafe def server.stop.woke(
  +limit: U32,
  +stage: Step.Stage,
  r: U32 & U32
) -> IO(Unit):
  (elapsed, open) = r
  server.stop.go(limit, stage,
    Step.step.stop.next(stage, limit, elapsed, open))

# watch over one serve that never ends, and say on `done` when its stop is
# over; a serve that does not stop says so at once, which nobody hears
@unsafe def server.stop.guard(+limit: U32, +done: Chan(Unit)) -> IO(Unit):
  IO.bind(Unit, Unit,
    server.stop.go(limit, Step.Answering{},
      Bool.pick(Step.Halt, U32.is_eq(limit, 0), Step.Halted{},
        Step.Waits{0})),
    _u => server.done.say(done))

# an accept's outcome, and whether it is that of a stop: ECANCELED (125)
def server.stop.accept.un(
  r: Listener & Result<&1, &1, U32 & String, Socket>
) -> IO(Listener & Step.Accept<Socket> & Bool):
  (lst, res) = r
  match res:
    case Fail{(+code, why)}:
      IO.pure(Listener & Step.Accept<Socket> & Bool, (lst,
        (Step.step.accepted(Socket, Fail{(code, why)}), U32.is_eq(code, 125))))
    case Done{sock}:
      IO.pure(Listener & Step.Accept<Socket> & Bool,
        (lst, (Step.step.accepted(Socket, Done{sock}), False{})))

# after an accept: a stop closes the listener and waits for the guard;
# otherwise as any accept loop goes on
def server.forever.next(
  stopped: Bool,
  +pool: Step.Pool,
  r: Listener & Step.Accept<Socket>,
  fork: Socket -> IO(Unit),
  again: Listener -> IO(Unit),
  idle: Listener -> IO(Unit),
  missed: Listener -> IO(Unit)
) -> IO(Unit):
  match stopped:
    case True{}:
      (lst, _got) = r
      IO.bind(Unit, Unit, Listener.close(lst),
        _u => server.join(1n, Step.step.pool.done(pool)))
    case False{}:
      server.loop.got(pool, False{}, r, fork, again, idle, missed)

# the same, from the accept's answer
def server.forever.got(
  +pool: Step.Pool,
  r: Listener & Step.Accept<Socket> & Bool,
  fork: Socket -> IO(Unit),
  again: Listener -> IO(Unit),
  idle: Listener -> IO(Unit),
  missed: Listener -> IO(Unit)
) -> IO(Unit):
  (lst, (got, stopped)) = r
  server.forever.next(stopped, pool, (lst, got), fork, again, idle, missed)

# one accept of a serve with no end: bend-kit-wire's own for one that does
# not stop (`limit` 0)
def server.stop.accept(
  listener: Listener,
  off: Bool
) -> IO(Listener & Result<&1, &1, U32 & String, Socket>):
  match off:
    case True{}:
      W.accept.deadline(listener, server.wait())
    case False{}:
      Stop.stop.accept(listener)

# the accept loop with no limit, which ends only on a signal; its pool is
# untracked, so its forks do not say they are done
@unsafe def server.forever.go(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  +ctx: C,
  +pool: Step.Pool,
  +limit: U32,
  listener: Listener
) -> IO(Unit):
  IO.bind(Listener & Step.Accept<Socket> & Bool, Unit,
    IO.bind(Listener & Result<&1, &1, U32 & String, Socket>,
      Listener & Step.Accept<Socket> & Bool, server.stop.accept(listener, U32.is_eq(limit, 0)),
      server.stop.accept.un),
    r => server.forever.got(pool, r,
      sock => server.fork(~C, handle, adorn, ctx, sock, pool),
      l => server.forever.go(~C, handle, adorn, ctx, pool, limit, l),
      l => server.forever.go(~C, handle, adorn, ctx, pool, limit, l),
      l => server.forever.go(~C, handle, adorn, ctx, pool, limit, l)))

# server.serve_forever_octets_within, with `adorn` given every
# reply the server writes itself
# (400, 408, 413, 431; laws/OwnRepliesAdorned.bend)
# listen and serve with a handler of octets and a context value until the process
# is stopped, at most `max` connections at once (0: no limit), giving a client
# `wait` ms and 2 ms for each octet (0: no limit), a request whose body has over
# `most` octets answered 413 (0: no limit, laws/OversizedBodiesAreRefused.bend)
@unsafe def server.serve_forever_octets_adorned(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  +ctx: C,
  host: String,
  port: U32,
  +max: U32,
  wait: U32,
  most: U32
) -> IO(Unit):
  do IO<Unit>:
    # before the port is open: a client that has connected is answered
    +limit : U32 <- Stop.stop.watch(Step.step.stop.default())
    lst : Listener <- server.listen(host, port)
    +slots : Chan(Unit) <- server.slots(max)
    +done : Chan(Unit) <- Chan.new(Unit, 1)
    +open : Chan(Unit) <- Chan.new(Unit, 1)
    +pool : Step.Pool <- server.idling(Step.step.pool.within(
      Step.step.pool(slots, max, done, False{}, wait, open), most))
    IO.spawn(Unit, server.stop.guard(limit, done))
    server.forever.go(~C, handle, adorn, ctx, pool, limit, lst)

# the same, the server's replies as it makes them
@unsafe def server.serve_forever_octets_within(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  ctx: C,
  host: String,
  port: U32,
  max: U32,
  wait: U32,
  most: U32
) -> IO(Unit):
  server.serve_forever_octets_adorned(~C, handle, Step.step.as.is, ctx, host,
    port, max, wait, most)

# the same with no limit on a body
@unsafe def server.serve_forever_octets(
  ~C: Data,
  ~handle: C -> Raw -> IO(Answer),
  +ctx: C,
  host: String,
  port: U32,
  +max: U32,
  wait: U32
) -> IO(Unit):
  server.serve_forever_octets_within(~C, handle, ctx, host, port, max, wait, 0)

# the same, with a handler of text
@unsafe def server.serve_forever_opts(
  ~C: Data,
  ~handle: C -> Req -> IO(Answer),
  ctx: C,
  host: String,
  port: U32,
  max: U32,
  wait: U32
) -> IO(Unit):
  server.serve_forever_octets(~C, ~(c => r => server.textual(~C, handle, c, r)), ctx,
    host, port, max, wait)

# the same, giving a client server.client.ms()
@unsafe def server.serve_forever_with(
  ~C: Data,
  ~handle: C -> Req -> IO(Answer),
  ctx: C,
  host: String,
  port: U32,
  max: U32
) -> IO(Unit):
  server.serve_forever_opts(~C, handle, ctx, host, port, max,
    server.client.ms())

# --- the text handlers (no context) ---

# a `_with` request as the text request a plain handler takes
def server.plain(r: Req) -> Http.Request:
  Req{method, target, headers, body, bytes} = r
  Http.Request{method, target, headers, body}

# a text reply as an answer
def server.text(reply: Http.Reply) -> IO(Answer):
  match reply:
    case Http.Torn{why}:
      IO.pure(Answer, TextReply{500, [], why})
    case Http.Reply{status, headers, body}:
      IO.pure(Answer, TextReply{status, headers, body})

# a plain IO handler as a `_with` one
def server.wrap.io(
  ~handle: Http.Request -> IO(Http.Reply),
  r: Req
) -> IO(Answer):
  IO.bind(Http.Reply, Answer, handle(server.plain(r)), server.text)

# listen and serve up to `limit` connections with an IO handler
def server.serve_io(
  ~handle: Http.Request -> IO(Http.Reply),
  host: String,
  port: U32,
  limit: U32
) -> IO(Unit):
  server.serve_io_with(~Unit, ~(_u => r => server.wrap.io(handle, r)), Unit{},
    host, port, limit, 0)

# a pure handler as an IO one
def server.lift(
  ~handle: Http.Request -> Http.Reply,
  req: Http.Request
) -> IO(Http.Reply):
  IO.pure(Http.Reply, handle(req))

# listen and serve up to `limit` connections
def server.serve(
  ~handle: Http.Request -> Http.Reply,
  host: String,
  port: U32,
  limit: U32
) -> IO(Unit):
  server.serve_io(~(req => server.lift(handle, req)), host, port, limit)

# serve exactly one connection then stop
def server.once(
  ~handle: Http.Request -> Http.Reply,
  host: String,
  port: U32
) -> IO(Unit):
  server.serve(handle, host, port, 1)

# listen and serve with an IO handler until the process is stopped
@unsafe def server.serve_forever(
  ~handle: Http.Request -> IO(Http.Reply),
  host: String,
  port: U32
) -> IO(Unit):
  server.serve_forever_with(~Unit, ~(_u => r => server.wrap.io(handle, r)), Unit{},
    host, port, 0)

# --- CORS (cors.bend), for pure handlers ---

# turn a bad request into 400; otherwise call the handler
def server.dispatch(
  ~handle: Http.Request -> Http.Reply,
  req: Http.Request
) -> Http.Reply:
  match req:
    case Http.Bad{why}:
      Http.Reply{400, [], why}
    case Http.Request{method, target, headers, body}:
      handle(Http.Request{method, target, headers, body})

# apply HEAD body stripping once the method token is known
def server.reply.built(
  ~handle: Http.Request -> Http.Reply,
  method: String,
  req: Http.Request
) -> Http.Reply:
  Http.reply.for(method, server.dispatch(handle, req))

# HEAD responses are written with an empty body (RFC 9110 §9.3.2)
def server.reply.text(
  ~handle: Http.Request -> Http.Reply,
  req: Http.Request
) -> Http.Reply:
  match req:
    case Http.Bad{why}:
      server.dispatch(handle, Http.Bad{why})
    case Http.Request{+method, target, headers, body}:
      server.reply.built(handle, method,
        Http.Request{method, target, headers, body})

# CORS preflight or simple headers, after HEAD bodies are dropped
def server.cors_reply(
  ~handle: Http.Request -> Http.Reply,
  cfg: Cors.Cfg,
  +req: Http.Request
) -> Http.Reply:
  Cors.cors.on(cfg, req, server.reply.text(handle, req))
