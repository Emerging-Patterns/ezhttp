# ezhttp/src/wirespec: what the client sends, when it has heard a whole
# answer, and what a failed socket call is reported as, pure. Kept apart from
# wire.bend (bend-kit-wire's effects) so the proof gate can import it.
# wire.bend and fetch.bend act on what is decided here.
#
# A failed exchange's answer is a non-zero status on its first line, then
# the reason (wire.fail); a successful one is the response's octets, which
# wire.bend keeps packed and packed.bend reads. What is guaranteed
# is under laws/, such as laws/RequestLineAndHost.bend.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./http.bend as Http
import ./url.bend as Url
import ./body.bend as Body
import ./pct.bend as Pct
import ./safe.bend as Safe

# --- the deadline ---

# the deadline of an exchange with no timeout: 60 s, in milliseconds
def wire.ms.dflt() -> U32:
  60000

# a timeout once it is known whether it is 0
def wire.ms.pick(ms: U32, zero: Bool) -> U32:
  match zero:
    case True{}:
      1
    case False{}:
      ms

# a timeout as a deadline bend-kit-wire reads: 0 would be none there, so it
# is 1 ms
def wire.ms.at(+ms: U32) -> U32:
  wire.ms.pick(ms, U32.is_eq(ms, 0))

# the deadline every socket call of an exchange gets: the timeout it was
# made with, or the default (laws/DeadlineIsTimeout.bend,
# laws/TimeoutZeroIsOneMs.bend)
def wire.ms.of(m: Maybe<&2, U32>) -> U32:
  match m:
    case None{}:
      wire.ms.dflt()
    case Some{ms}:
      wire.ms.at(ms)

# the longest deadline bend-kit-wire takes for a send: 2^31 - 1 ms, about 24
# days
def wire.ms.max() -> U32:
  2147483647

# a deadline once it is known whether a send takes it
def wire.ms.fit(ms: U32, fits: Bool) -> U32:
  match fits:
    case True{}:
      ms
    case False{}:
      wire.ms.max()

# the deadline a send gets: the exchange's, or the longest one a send takes
# when it is longer still (laws/SendDeadlineFits.bend)
def wire.ms.send(+ms: U32) -> U32:
  wire.ms.fit(ms, U32.is_le(ms, wire.ms.max()))

# --- the answer ---

# the wire status for an exchange that ran out of time (curl's
# CURLE_OPERATION_TIMEDOUT)
def wire.late() -> U32:
  28

# what a failed exchange is reported as: a timeout is marked, any other
# failure's reason is kept as it is
def wire.why.of(why: String, late: Bool) -> String:
  match late:
    case True{}:
      "timed out: " ++ why
    case False{}:
      why

# a failed exchange's status and reason as the reason the client reports
def wire.why(code: Maybe<&2, U32>, why: String) -> String:
  match code:
    case None{}:
      why
    case Some{n}:
      wire.why.of(why, U32.is_eq(n, wire.late()))

# whether a reported reason is a timeout
def wire.timed_out(why: String) -> Bool:
  String.starts_with(why, "timed out: ")

# --- what is sent ---

# what a request to a URL becomes: nothing when the URL did not parse or the
# request cannot be written (wire.plan), with the reason, else
# the scheme (secure or not), the host to connect to (Url.dial), port, method
# and request text the effect is given; the answer is read by that method (wire.read.next)
type Exchange is Data:
  NoUrl{why: String}
  Exchange{secure: Bool, host: String, port: U32, method: String, req: String}

# the exchange once it is known whether the scheme wants TLS
def wire.exchange.at(
  +method: String,
  +secure: Bool,
  +host: String,
  +port: U32,
  path: String,
  headers: List<&2, Http.Header>,
  body: String
) -> Exchange:
  Exchange{secure, Url.dial(host), port, method,
    Http.request.at(method, secure, host, port, path, headers, body)}

# the method an exchange is sent and read by, none when nothing is sent
def wire.exchange.method(ex: Exchange) -> Maybe<&2, String>:
  match ex:
    case NoUrl{why}:
      None{}
    case Exchange{secure, host, port, method, req}:
      Some{method}

# a request with this method, headers and body to a URL that came apart
def wire.exchange(
  method: String,
  l: Url.Loc,
  headers: List<&2, Http.Header>,
  body: String
) -> Exchange:
  match l:
    case Url.Bad{why}:
      NoUrl{why}
    case Url.Loc{scheme, host, port, path}:
      +secure = String.eq(scheme, "https")
      wire.exchange.at(method, secure, host, port, path, headers, body)

# a request with n octets of body to a URL that came apart: the request text
# ends at the blank line, and the octets go after it
def wire.exchange.octets(
  +method: String,
  l: Url.Loc,
  headers: List<&2, Http.Header>,
  n: Nat
) -> Exchange:
  match l:
    case Url.Bad{why}:
      NoUrl{why}
    case Url.Loc{scheme, +host, +port, path}:
      +secure = String.eq(scheme, "https")
      Exchange{secure, Url.dial(host), port, method,
        Http.request.head.at(method, secure, host, port, path, headers, n)}

# a request with a body of this shape to a URL that came apart: text inside
# the request text as UTF-8, octets after it
# (laws/OctetBodiesSentUnchanged.bend)
def wire.exchange.body(
  method: String,
  l: Url.Loc,
  headers: List<&2, Http.Header>,
  b: Body.Shape
) -> Exchange:
  match b:
    case Body.ShapeText{text}:
      wire.exchange(method, l, headers, text)
    case Body.ShapeOctets{n}:
      wire.exchange.octets(method, l, headers, U32.to_nat(n))

# a GET over a connection that may be kept, to a URL that came apart
# (laws/KeptGetIsAGet.bend)
def wire.exchange.kept(l: Url.Loc, headers: List<&2, Http.Header>) -> Exchange:
  match l:
    case Url.Bad{why}:
      NoUrl{why}
    case Url.Loc{scheme, +host, +port, path}:
      +secure = String.eq(scheme, "https")
      Exchange{secure, Url.dial(host), port, "GET",
        Http.request.kept(secure, host, port, path, headers)}

# --- what is not sent (laws/UnsafeRequestNotSent.bend) ---

# why a request is not sent once a part of it is known to be fit or not: the
# rest of the check decides when it is
def wire.unfit.or(
  fit: Bool,
  why: String,
  rest: Unit -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match fit:
    case True{}:
      rest(Unit{})
    case False{}:
      Some{"not sent: " ++ why}

# the reasons, by the part that is not fit. A field's value is not shown,
# since it may be a credential.
def wire.no.method() -> String:
  "the method is not an HTTP token"

def wire.no.scheme() -> String:
  "the URL's scheme is not http or https"

def wire.no.host() -> String:
  "the URL's host is empty or holds a space or control character"

def wire.no.path() -> String:
  "the URL holds a space or control character; percent-encode it"

def wire.no.name(name: String) -> String:
  "`" ++ Safe.flat(name) ++ "` is not a header name"

def wire.no.value(name: String) -> String:
  "the value of header " ++ name ++ " holds a CR, LF or NUL"

# why the caller's fields cannot be sent, if they cannot: a name that is not
# a token, or a value that would not end where it should
def wire.unfit.fields(hs: List<&2, Http.Header>) -> Maybe<&2, String>:
  match hs:
    case []:
      None{}
    case Http.H{+name, value} <> t:
      wire.unfit.or(Safe.token(name), wire.no.name(name),
        _u => wire.unfit.or(Safe.value(value), wire.no.value(name),
          _v => wire.unfit.fields(t)))

# why a request cannot be sent, if it cannot: its scheme is one ezhttp does
# not speak, its method is not a token, its host or path is not one word, or
# a field is not fit
def wire.unfit(
  method: String,
  scheme: String,
  host: String,
  path: String,
  headers: List<&2, Http.Header>
) -> Maybe<&2, String>:
  wire.unfit.or(Url.is_http(scheme), wire.no.scheme(),
    _s => wire.unfit.or(Safe.token(method), wire.no.method(),
      _u => wire.unfit.or(Safe.word(host), wire.no.host(),
        _v => wire.unfit.or(Safe.word(path), wire.no.path(),
          _w => wire.unfit.fields(headers)))))

# an exchange that is made only when there is no reason not to
def wire.plan.of(why: Maybe<&2, String>, go: Unit -> Exchange) -> Exchange:
  match why:
    case None{}:
      go(Unit{})
    case Some{w}:
      NoUrl{w}

# the exchange a client makes for a request: wire.exchange.body's, or none
# when a part of the request would not stand on its line
def wire.plan(
  +method: String,
  l: Url.Loc,
  +headers: List<&2, Http.Header>,
  b: Body.Shape
) -> Exchange:
  match l:
    case Url.Bad{why}:
      NoUrl{why}
    case Url.Loc{+scheme, +host, port, +path}:
      wire.plan.of(wire.unfit(method, scheme, host, path, headers),
        _u => wire.exchange.body(method, Url.Loc{scheme, host, port, path},
          headers, b))

# the exchange a pool makes for a GET, judged as wire.plan judges it
def wire.plan.kept(l: Url.Loc, +headers: List<&2, Http.Header>) -> Exchange:
  match l:
    case Url.Bad{why}:
      NoUrl{why}
    case Url.Loc{+scheme, +host, port, +path}:
      wire.plan.of(wire.unfit("GET", scheme, host, path, headers),
        _u => wire.exchange.kept(Url.Loc{scheme, host, port, path}, headers))

# --- what is heard ---

# an answer's status: the number on its first line, if it is one
def wire.code.of(c: Http.Cut, raw: String) -> Maybe<&2, U32>:
  match c:
    case Http.NoCut{}:
      U32.read(raw)
    case Http.Cut{before, after}:
      U32.read(before)

# an answer's status line as a number
def wire.code(+raw: String) -> Maybe<&2, U32>:
  wire.code.of(Http.divide(raw, "\n"), raw)

# the text after an answer's first newline
def wire.text.of(c: Http.Cut) -> String:
  match c:
    case Http.NoCut{}:
      ""
    case Http.Cut{before, after}:
      after

# the text after an answer's first newline
def wire.text(raw: String) -> String:
  wire.text.of(Http.divide(raw, "\n"))

# whether a status is success (0)
def wire.ok.of(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{n}:
      U32.is_eq(n, 0)

# whether an answer has status 0
def wire.ok(raw: String) -> Bool:
  wire.ok.of(wire.code(raw))

# the text a list of pieces, newest first, stands for
def wire.joined(ps: List<&2, String>) -> String:
  match ps:
    case []:
      ""
    case p <> rest:
      wire.joined(rest) ++ p

# the pieces put together onto what follows them, each copied once
def wire.join.go(ps: List<&2, String>, acc: String) -> String:
  match ps:
    case []:
      acc
    case p <> rest:
      wire.join.go(rest, p ++ acc)

# the text a list of pieces, newest first, stands for, built in one pass
def wire.join(ps: List<&2, String>) -> String:
  wire.join.go(ps, "")

# where a response to a request with this method stands before anything has
# been received
def wire.got(+method: String) -> Http.Hear:
  Http.hear.of(method, "")

# after a read: read again from where the response now stands, or it has all
# been received
type Read is Data:
  Again{hear: Http.Hear}
  Heard{}

# where the response stands after a read, judged
def wire.read.done(+h: Http.Hear, done: Bool) -> Read:
  match done:
    case True{}:
      Heard{}
    case False{}:
      Again{h}

# where the response stands after a read, judged
def wire.read.with(+h: Http.Hear) -> Read:
  wire.read.done(h, Http.hear.done(h))

# a read that brought text, or found the connection closed
def wire.read.got(h: Http.Hear, +text: String, closed: Bool) -> Read:
  match closed:
    case True{}:
      Heard{}
    case False{}:
      wire.read.with(Http.hear.more(h, text))

# what to do after a read brought this text, judged from where the response
# stood (laws/ReadsJudgedByCount.bend)
def wire.read.next(h: Http.Hear, +text: String) -> Read:
  wire.read.got(h, text, String.is_empty(text))

# a read of m octets judged by its count, when that is enough to judge it
def wire.read.counted(+h: Http.Hear, +m: Nat, counts: Bool) -> Maybe<&2, Read>:
  match counts:
    case True{}:
      Some{wire.read.with(Http.hear.more.n(h, m))}
    case False{}:
      None{}

# a read of m octets: none is the close
def wire.read.count.at(
  +h: Http.Hear,
  +m: Nat,
  closed: Bool
) -> Maybe<&2, Read>:
  match closed:
    case True{}:
      Some{Heard{}}
    case False{}:
      wire.read.counted(h, m, Http.hear.counts(h, m))

# what to do after a read of m octets, when their count alone decides it;
# none when their text is needed (wire.read.next)
# (laws/ReadsJudgedByCount.bend)
def wire.read.count(+h: Http.Hear, +m: Nat) -> Maybe<&2, Read>:
  wire.read.count.at(h, m, Nat.is_eq(m, 0n))

# the answer when the reads run out before the response ends
def wire.spent() -> String:
  "56\nthe answer did not end within 65536 reads"

# the reason a failed exchange's answer is reported with (wire.why)
def wire.failed(+raw: String) -> String:
  wire.why(wire.code(raw), wire.text(raw))

# the response an exchange's answer holds, read by the request's method
# (laws/InterimResponsesSkipped.bend); a failed exchange is torn with the
# reason it is reported with (wire.why)
def wire.heard.of(+method: String, +raw: String, ok: Bool) -> Http.Reply:
  match ok:
    case False{}:
      Http.Torn{wire.failed(raw)}
    case True{}:
      Http.parse.to(method, wire.text(raw))

# the reason phrase of the response an exchange's answer holds
# (laws/ReasonPhraseFromFinalHead.bend); a failed exchange's is read from
# its reason and not used
def wire.phrase(raw: String) -> String:
  Http.phrase.to(wire.text(raw))

# the response an exchange's answer holds
def wire.heard(+method: String, +raw: String) -> Http.Reply:
  wire.heard.of(method, raw, wire.ok(raw))

# --- what goes on the wire (laws/OctetBodiesSentUnchanged.bend) ---

# a request text's UTF-8 octets, one character each, onto the octets after
# it: what the laws say is sent
def wire.payload.text(s: String, rest: String) -> String:
  match s:
    case SNil{}:
      rest
    case SCon{Chr{+cp}, t}:
      Body.octets.chars(Pct.utf8(cp)) ++ wire.payload.text(t, rest)

# a character's octets in front of those so far, last octet first. One below
# U+0080 is its own octet, and is put there without a list made of it
def wire.payload.put(+cp: U32, so_far: String, plain: Bool) -> String:
  match plain:
    case True{}:
      SCon{Char.from_u32(cp), so_far}
    case False{}:
      String.reverse.go(
        Body.octets.chars(Pct.utf8.two(cp, U32.is_lt(cp, 2048))), so_far)

# the same octets after those so far, last octet first; it calls itself last,
# so that the interpreter's stack holds a long body
def wire.payload.go(s: String, so_far: String) -> String:
  match s:
    case SNil{}:
      String.reverse(so_far)
    case SCon{Chr{+cp}, t}:
      wire.payload.go(t, wire.payload.put(cp, so_far, U32.is_lt(cp, 128)))

# whether every character of a text is below U+0080, given whether those
# before `s` were
def wire.plain(s: String, so_far: Bool) -> Bool:
  match s so_far:
    case _ False{}:
      False{}
    case SNil{} True{}:
      True{}
    case SCon{Chr{+cp}, t} True{}:
      wire.plain(t, U32.is_lt(cp, 128))

# a text's octets, given whether it is plain: then it is its own octets
def wire.payload.of(req: String, plain: Bool) -> String:
  match plain:
    case True{}:
      req
    case False{}:
      wire.payload.go(req, "")

# the octets of a request text, one character each: its UTF-8 (the body's
# octets go after them)
def wire.payload(+req: String) -> String:
  wire.payload.of(req, wire.plain(req, True{}))

# --- what is sent, packed ---

# how many characters a text has when each is below U+0080, and none
# otherwise, given how many were before `s` and whether those were: one walk
# for wire.plain's answer and Bytes.count's
def wire.sized(s: String, +n: U32, so_far: Bool) -> Maybe<&2, U32>:
  match s so_far:
    case _ False{}:
      None{}
    case SNil{} True{}:
      Some{n}
    case SCon{Chr{+cp}, t} True{}:
      wire.sized(t, U32.add(n, 1), U32.is_lt(cp, 128))

# a text's octets packed, given its count when it is plain: then it is not
# counted again
def wire.octets.of(req: String, size: Maybe<&2, U32>) -> Bytes.Bytes:
  match size:
    case Some{+n}:
      Bytes.Bytes{n, Bytes.from.go(req, Bytes.alloc(n), 0, 0)}
    case None{}:
      Bytes.from_string(wire.payload.go(req, ""))

# the octets of a text, packed: wire.payload's
# (laws/OctetBodiesSentUnchanged.bend)
def wire.octets(+req: String) -> Bytes.Bytes:
  wire.octets.of(req, wire.sized(req, 0, True{}))

# --- what a failed socket call is reported as ---
# laws/FailuresReportedByPhase.bend, laws/ErrnoNamesAreLinux.bend

# where in an exchange a call failed
type Phase is Data:
  Resolve{}
  Connect{}
  Handshake{}
  Send{}
  Receive{}

# the error number a call that ran out of time fails with (Linux ETIMEDOUT)
def wire.etimedout() -> U32:
  110

# the Linux errno symbols this table names
def wire.errnos() -> List<&2, Http.Phrase>:
  [Http.P{1, "EPERM"}, Http.P{2, "ENOENT"}, Http.P{4, "EINTR"},
    Http.P{5, "EIO"}, Http.P{9, "EBADF"}, Http.P{11, "EAGAIN"},
    Http.P{12, "ENOMEM"}, Http.P{13, "EACCES"}, Http.P{22, "EINVAL"},
    Http.P{23, "ENFILE"}, Http.P{24, "EMFILE"}, Http.P{32, "EPIPE"},
    Http.P{71, "EPROTO"}, Http.P{88, "ENOTSOCK"},
    Http.P{93, "EPROTONOSUPPORT"}, Http.P{97, "EAFNOSUPPORT"},
    Http.P{98, "EADDRINUSE"}, Http.P{99, "EADDRNOTAVAIL"},
    Http.P{100, "ENETDOWN"}, Http.P{101, "ENETUNREACH"},
    Http.P{103, "ECONNABORTED"}, Http.P{104, "ECONNRESET"},
    Http.P{105, "ENOBUFS"}, Http.P{106, "EISCONN"},
    Http.P{107, "ENOTCONN"}, Http.P{110, "ETIMEDOUT"},
    Http.P{111, "ECONNREFUSED"}, Http.P{112, "EHOSTDOWN"},
    Http.P{113, "EHOSTUNREACH"}, Http.P{114, "EALREADY"},
    Http.P{115, "EINPROGRESS"}]

# a name from the table, or `errno` when it has none
def wire.errno.or(name: String) -> String:
  match name:
    case SNil{}:
      "errno"
    case SCon{h, t}:
      SCon{h, t}

# an error number's name (laws/ErrnoNamesAreLinux.bend)
def wire.errno.name(+n: U32) -> String:
  wire.errno.or(Http.reason.in(wire.errnos(), n))

# an error number as a reason names it: `<name> (<n>)`
def wire.cause(+n: U32) -> String:
  wire.errno.name(n) ++ " (" ++ U32.show(n) ++ ")"

# a resolve's failure: bend-kit-dns reports a name with no address as
# ENOENT, whose name would read as a missing file, so only the host is named
def wire.fail.resolve(host: String, +n: U32, none: Bool) -> String:
  match none:
    case True{}:
      "6\ncould not resolve " ++ host
    case False{}:
      "6\ncould not resolve " ++ host ++ ": " ++ wire.cause(n)

# a call that ran out of time, by its phase
def wire.fail.late(
  p: Phase,
  host: String,
  +port: U32,
  +ms: U32,
  +n: U32
) -> String:
  match p:
    case Resolve{}:
      wire.fail.resolve(host, n, U32.is_eq(n, 2))
    case Connect{}:
      "28\nconnecting to " ++ host ++ " port " ++ U32.show(port)
        ++ " took over " ++ U32.show(ms) ++ " ms"
    case Handshake{}:
      "28\nthe TLS handshake with " ++ host ++ " took over " ++ U32.show(ms)
        ++ " ms"
    case Send{}:
      "28\nsending the request to " ++ host ++ " took over " ++ U32.show(ms)
        ++ " ms"
    case Receive{}:
      "28\n" ++ host ++ " sent nothing for " ++ U32.show(ms) ++ " ms"

# a call that failed for another reason, by its phase
def wire.fail.other(
  p: Phase,
  host: String,
  +port: U32,
  +n: U32,
  why: String
) -> String:
  match p:
    case Resolve{}:
      wire.fail.resolve(host, n, U32.is_eq(n, 2))
    case Connect{}:
      "7\ncould not reach " ++ host ++ " port " ++ U32.show(port) ++ ": "
        ++ wire.cause(n)
    case Handshake{}:
      "35\nthe TLS handshake with " ++ host ++ " failed: " ++ wire.cause(n)
        ++ ": " ++ why
    case Send{}:
      "55\nthe request to " ++ host ++ " could not be sent: " ++ wire.cause(n)
    case Receive{}:
      "56\nthe answer from " ++ host ++ " was cut short: " ++ wire.cause(n)

# a failure once it is known whether it ran out of time
def wire.fail.of(
  p: Phase,
  host: String,
  +port: U32,
  +ms: U32,
  +n: U32,
  why: String,
  late: Bool
) -> String:
  match late:
    case True{}:
      wire.fail.late(p, host, port, ms, n)
    case False{}:
      wire.fail.other(p, host, port, n, why)

# the exchange's answer when a call in this phase failed with error number n
# and reason why, with deadline ms (laws/FailuresReportedByPhase.bend).
#
# Trusted, not proved: bend-kit-wire and bend-kit-dns report a failed call
# as the platform's errno number and its `strerror` text, except that
# `tls.connect` reports a failed handshake as EPROTO with OpenSSL's verify
# reason (or `TLS handshake failed`), and `lookup.all` reports a name that
# does not resolve as ENOENT, a temporary failure as EAGAIN, running out of
# memory as ENOMEM and any other getaddrinfo failure as EIO; a call whose
# deadline passes fails with ETIMEDOUT and no other call does. The names
# laws/ErrnoNamesAreLinux.bend gives are Linux's numbering. It is foreign C
# and JS reading errno, getaddrinfo and OpenSSL, which no law reaches. What
# each number is named and what a failed exchange is reported as are proved
# (laws/FailuresReportedByPhase.bend, laws/ErrnoNamesAreLinux.bend), and
# that the reason reaches `Client.Err` unchanged
# (laws/TimeoutsReadAsTimedOut.bend, laws/InterimResponsesSkipped.bend).
def wire.fail(
  p: Phase,
  host: String,
  +port: U32,
  +ms: U32,
  +n: U32,
  why: String
) -> String:
  wire.fail.of(p, host, port, ms, n, why, U32.is_eq(n, wire.etimedout()))
