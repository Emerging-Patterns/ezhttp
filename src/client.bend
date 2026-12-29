# ezhttp/src/client: fetch a URL. URL and HTTP parsing joined to the wire effect.
# Answers a structured Response (status + headers + body), not a hub-style
# "0\n…" string contract.
#
# Trusted, not proved: this module and src/wire.bend act on
# src/wirespec.bend's answers in order. For a `NoUrl` they answer `Err` with
# its reason and open nothing; otherwise they resolve the exchange's host
# (`Dns.resolve.literal.all`, else `Dns.lookup.all`), connect to its
# addresses in turn until one connects, have that socket send at once
# (src/nodelay.bend), run the TLS handshake with the host when the
# exchange is secure, and send `wire.payload` of the request
# followed by the body's octets (`body.shape`), each call with the deadline
# `wire.ms.of` gives, a send with what `wire.ms.send` makes of it; a failed
# call is answered `wire.fail` of its phase, its error number and its reason
# (the last address's, for the connect), and nothing after it is done. Then,
# from the state `wire.got(method)` for the
# exchange's method, they receive up to 65536 octets at a time and append
# each receive's octets, packed, to those before it (`Bytes.append`); they
# judge each receive with `wire.read.count` of its count of octets, and only
# when that answers none with `wire.read.next` of a copy of its octets as
# text, dropped after the judging; they read again with the state the
# judging gives back until it answers `Heard`, and give up with status 56
# after 65536 receives. A failed exchange's socket is closed with the
# failure, and this module's exchanges close theirs once the response is
# heard (src/pool.bend may keep its own). A failed exchange
# is `Err` with the reason `wire.failed` reads from its answer. Otherwise
# the answer is the octets received, and the response is what `packed.reply`
# reads from them by the exchange's method: a torn one as `Err` with its
# reason, any other as a `Response` with its status, its header fields and
# reason phrase as text (`Qs.octets.headers`, `Qs.octets.text`), and its
# body's octets, packed, as `bytes`; `body_text` (`client.text`) decodes
# them as UTF-8 only when called. Every client function builds its exchange
# with `wire.plan` from the shape of the body it is given.
# `http.request_opts` sends the method, headers and body it is given, and
# `http.post_opts`, `http.put_opts` and `http.delete_opts` are it with
# `POST`, `PUT` and `DELETE` and `follow` unset. `http.timed_out` is false
# for a `Response` and `wire.timed_out` of an `Err`'s reason. It is IO
# sequencing over bend-kit-wire's effects, which no law can state, and this
# module reaches those effects, so no law file can import even its pure
# helpers (`http.answer`, `client.timed_out`). Every decision it acts on is
# src/wirespec.bend's, proved under laws/ (the client's guarantees, such as
# laws/RequestLineAndHost.bend).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./url.bend as Url
import ./http.bend as Http
import ./body.bend as Body
import ./wire.bend as Wire
import ./wirespec.bend as Spec
import ./redirect.bend as Redirect
import ./auth.bend as Auth
import ./qs.bend as Qs
import ./packed.bend as Packed

# structured client result: transport/parse error, or an HTTP response: its
# status, its header fields and reason phrase as text (decoded from the
# octets received as UTF-8, laws/OctetsDecodeAsUtf8.bend,
# laws/ReasonPhraseFromFinalHead.bend), and its body's octets as they
# arrived, packed (`client.text` decodes them when asked)
type Response is Type:  # noqa: L001 the wire effect keeps src/client.bend out of law files (trusted above)
  Err{why: String}
  Response{status: U32, headers: List<&2, Http.Header>, reason: String,
    bytes: Bytes.Bytes}

# a body's octets decoded as UTF-8 (laws/OctetsDecodeAsUtf8.bend)
def client.text(b: Bytes.Bytes) -> String:
  Qs.octets.text(Bytes.to_string(b))

# a response read off its octets as a client Response, its head's octet text
# decoded
def from.got(g: Packed.Got) -> Response:
  match g:
    case Packed.Torn{why}:
      Err{why}
    case Packed.Got{status, headers, reason, _keep, body}:
      Response{status, Qs.octets.headers(headers), Qs.octets.text(reason), body}

# an exchange's answer as a client Response, read by the request's method
# (packed.bend packed.reply: interim 1xx heads skipped, no body for HEAD, 1xx,
# 204 or 304); a failed exchange keeps its reason (wirespec.bend wire.failed)
def http.answer(+method: String, a: Wire.Answer) -> Response:
  match a:
    case Wire.Failed{answer}:
      Err{Spec.wire.failed(answer)}
    case Wire.Received{octets}:
      from.got(Packed.packed.reply(method, octets))

# an exchange as wirespec.bend wrote it, with the body's octets after it:
# sent and read by its own method, or the URL's reason
def http.send(ex: Spec.Exchange, tail: Bytes.Bytes) -> IO(Response):
  match ex:
    case Spec.NoUrl{why}:
      IO.pure(Response, Err{why})
    case Spec.Exchange{secure, host, port, +method, req}:
      do IO<Response>:
        a : Wire.Answer <- Wire.wire.talk(secure, host, port, method, req, tail)
        return http.answer(method, a)

# an exchange for a body of this shape, sent with the body's octets
def http.loc.shaped(
  method: String,
  l: Url.Loc,
  headers: List<&2, Http.Header>,
  r: Body.Shape & Bytes.Bytes
) -> IO(Response):
  (shape, tail) = r
  http.send(Spec.wire.plan(method, l, headers, shape), tail)

# a URL that came apart (or not) into an HTTP exchange with this body
def http.loc(
  method: String,
  l: Url.Loc,
  headers: List<&2, Http.Header>,
  body: Body.Body
) -> IO(Response):
  http.loc.shaped(method, l, headers, Body.body.shape(body))

# an exchange as wirespec.bend wrote it, bounded by a timeout, sent and read
# by its own method
def http.send.timed(
  ms: U32,
  ex: Spec.Exchange,
  tail: Bytes.Bytes
) -> IO(Response):
  match ex:
    case Spec.NoUrl{why}:
      IO.pure(Response, Err{why})
    case Spec.Exchange{secure, host, port, +method, req}:
      do IO<Response>:
        a : Wire.Answer <- Wire.wire.talk.timed(secure, ms, host, port, method,
          req, tail)
        return http.answer(method, a)

# a timed exchange for a body of this shape
def client.timed.shaped(
  method: String,
  url: String,
  headers: List<&2, Http.Header>,
  ms: U32,
  r: Body.Shape & Bytes.Bytes
) -> IO(Response):
  (shape, tail) = r
  http.send.timed(ms, Spec.wire.plan(method, Url.parse(url), headers,
    shape), tail)

# a request with this method, headers and body, bounded by a timeout in
# milliseconds
def client.timed(
  method: String,
  url: String,
  headers: List<&2, Http.Header>,
  body: Body.Body,
  ms: U32
) -> IO(Response):
  client.timed.shaped(method, url, headers, ms, Body.body.shape(body))

# GET bounded by a timeout in milliseconds
def client.get.timed(
  url: String,
  headers: List<&2, Http.Header>,
  ms: U32
) -> IO(Response):
  client.timed("GET", url, headers, Body.Empty{}, ms)

# the next hop after a response (redirect.bend), and the response; a failed
# exchange stops
def client.hop(left: Nat, url: String, r: Response) -> Redirect.Hop & Response:
  match r:
    case Err{why}:
      (Redirect.Stop{}, Err{why})
    case Response{+status, +headers, reason, bytes}:
      (Redirect.redirect.plan(left, url, status, headers),
        Response{status, headers, reason, bytes})

# a response, or the GET its hop asks for
def client.after(
  p: Redirect.Hop & Response,
  go: String -> IO(Response)
) -> IO(Response):
  (hop, r) = p
  match hop:
    case Redirect.Stop{}:
      IO.pure(Response, r)
    case Redirect.Go{next}:
      go(next)

# GET, following redirects while `left` hops remain; `body` goes with this
# hop only. The answer is the last response, which is a redirect only when
# the hops ran out or its Location is not one redirect.bend follows.
#
# Trusted, not proved: it sends a GET to the URL it is given (with the
# caller's body on the first hop only), asks `redirect.plan` about the
# response with the hops it has left (10 to start), sends the next GET to a
# `Go` target with the headers `redirect.headers` gives, the same timeout and
# one hop fewer, and answers the response on a `Stop`, on a failed exchange,
# or when no hops are left. It is IO sequencing over the wire effect, which no law can
# state; every decision it acts on is src/redirect.bend's, proved under
# laws/ (the redirect guarantees, such as
# laws/RedirectsFollowLocation.bend and
# laws/CredentialsStayWithTheirOrigin.bend).
def client.follow(
  +left: Nat,
  +url: String,
  +headers: List<&2, Http.Header>,
  body: Body.Body,
  +ms: U32
) -> IO(Response):
  match left:
    case 0n:
      client.timed("GET", url, headers, body, ms)
    case 1n+p:
      do IO<Response>:
        r : Response <- client.timed("GET", url, headers, body, ms)
        client.after(client.hop(left, url, r),
          +next => client.follow(p, next,
            Redirect.redirect.headers(url, next, headers), Body.Empty{}, ms))

# a request once it is known whether it follows redirects
def client.request.go(
  go: Bool,
  method: String,
  url: String,
  headers: List<&2, Http.Header>,
  body: Body.Body,
  ms: U32
) -> IO(Response):
  match go:
    case True{}:
      client.follow(Redirect.redirect.max(), url, headers, body, ms)
    case False{}:
      client.timed(method, url, headers, body, ms)

# a request with a method, headers, body and timeout; it follows redirects
# when `follow` is set and the method is GET (redirect.bend
# redirect.follows), and answers its first response otherwise
def client.request.opts(
  +method: String,
  url: String,
  headers: List<&2, Http.Header>,
  body: Body.Body,
  ms: U32,
  follow: Bool
) -> IO(Response):
  client.request.go(Redirect.redirect.follows(method, follow), method, url,
    headers, body, ms)

# GET with headers and a timeout, following redirects when `follow` is set
def client.get.opts(
  url: String,
  headers: List<&2, Http.Header>,
  ms: U32,
  follow: Bool
) -> IO(Response):
  client.request.opts("GET", url, headers, Body.Empty{}, ms, follow)

# whether a response is the failure of an exchange that ran out of time
def client.timed_out(r: Response) -> Bool:
  match r:
    case Err{why}:
      Spec.wire.timed_out(why)
    case Response{status, headers, reason, bytes}:
      False{}

# GET
def client.get(url: String, headers: List<&2, Http.Header>) -> IO(Response):
  http.loc("GET", Url.parse(url), headers, Body.Empty{})

# HEAD (RFC 9110 §9.3.2)
def client.head(url: String, headers: List<&2, Http.Header>) -> IO(Response):
  http.loc("HEAD", Url.parse(url), headers, Body.Empty{})

# POST
def client.post(
  url: String,
  headers: List<&2, Http.Header>,
  body: Body.Body
) -> IO(Response):
  http.loc("POST", Url.parse(url), headers, body)

# PUT
def client.put(
  url: String,
  headers: List<&2, Http.Header>,
  body: Body.Body
) -> IO(Response):
  http.loc("PUT", Url.parse(url), headers, body)

# DELETE
def client.delete(
  url: String,
  headers: List<&2, Http.Header>,
  body: Body.Body
) -> IO(Response):
  http.loc("DELETE", Url.parse(url), headers, body)

# OPTIONS
def client.options(url: String, headers: List<&2, Http.Header>) -> IO(Response):
  http.loc("OPTIONS", Url.parse(url), headers, Body.Empty{})

# Authorization: Bearer … (auth.bend)
def client.bearer(token: String) -> Http.Header:
  Auth.auth.bearer(token)

# Authorization: Basic … (auth.bend; RFC 7617, RFC 4648 Base64)
def client.basic(user: String, password: String) -> Http.Header:
  Auth.auth.basic(user, password)
