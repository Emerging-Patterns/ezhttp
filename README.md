# ezhttp

HTTP client and server for [Bend 2](https://github.com/bendlang/bend).

## Install

It needs bend 2.0.38 or later (a failed `TCP.send` hands back the unsent
bytes as a list).
ezhttp is built and checked on the Bend [flake.nix](flake.nix) pins.

With [Bend](https://github.com/bendlang/bend) alone there is no install
step: import ezhttp by its hub name and `bend` fetches it from
[the hub](https://hub.bend-lang.com) into `~/.bend/lib` on the first run:

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
To pin it by content instead, import `0x<hash>/main.bend`, with the hash
<https://hub.bend-lang.com/name/ezhttp@0.35.0.0> answers with.
<!-- x-release-please-end -->

Or with [ez](https://github.com/Emerging-Patterns/ez), which records the
package in `ez.toml` (`ez init` makes one):

```
ez add Emerging-Patterns/ezhttp
```

## Usage

Shared types cover both sides: `Header`, structured `Request` / `Reply`
(status or method, headers, body). Request bodies are empty, UTF-8 text, or
packed octets (bend-kit-bytes `Bytes`). The HTTP API does not need JSON: `Request`, `Reply`, and the client
`Response` stay text and octets, and `encode` / `decode` take any codec. The
hub package is the HTTP library alone. `src/json.bend`, the optional
helper that calls [ezjson](https://github.com/Emerging-Patterns/ezjson), is
in this repository but not reachable from `main.bend`, so it is not in the
hub package; import ezjson from the hub to read a JSON body (below).

### Client

`http.get`, `http.head`, `http.post`, `http.put`, `http.delete`, and
`http.options` return a structured client `Response`, or `Err` with why the
exchange failed. A `Response` has the status, the header fields and the status
line's reason phrase as text (decoded from what arrived as UTF-8, U+FFFD for a
byte that is not), and `bytes`: the body's octets exactly as they arrived,
packed ([laws/OneOctetPerChar.bend](laws/OneOctetPerChar.bend)), so a binary
download is byte-exact. The body is never turned into text unless you ask:
`body_text(bytes)` decodes it as UTF-8.
`Response` holds `Bytes`, so it is a linear value: match on it once.
Content-Length and chunk sizes count octets. A response is read and framed on
its packed octets, so a 20 MB download peaks near 100 MB rather than 1.35 GB.
An exchange that fails says why: a connection that could not be made names its
cause, such as `could not reach 127.0.0.1 port 1: ECONNREFUSED (111)`.
A URL ezhttp cannot use as written is refused, not guessed at: a scheme other
than `http` and `https`
([laws/UnsafeRequestNotSent.bend](laws/UnsafeRequestNotSent.bend)), or a port
that is not a number up to 65535
([laws/UrlBadPortRefused.bend](laws/UrlBadPortRefused.bend)), sends nothing.
An IPv6 address goes in brackets, `http://[::1]:8080/`
([laws/UrlIpv6Host.bend](laws/UrlIpv6Host.bend)); one with a zone identifier
(`%25eth0`) is refused.
Pass custom headers: `bearer` writes `Authorization: Bearer …`, and `basic`
writes `Authorization: Basic …` (RFC 7617, RFC 4648). Sockets, TLS and
name resolution are [bend-kit](https://github.com/paymog/bend-kit)'s
(bend-kit-wire and bend-kit-dns, pinned by hash): `https` selects the TLS
path and port 443, and the certificate chain and host name are always
checked. OpenSSL 3 is loaded at run time; point `BEND_LIBSSL` at `libssl.so.3`
when it is not where the loader looks (`EZ_LIBSSL` is no longer read). Its
effects park on the runtime's event loop, so requests made under `IO.fork`
run side by side.

```
def status_and_text(r: Client.Response) -> String:
  match r:
    case Client.Err{why}:
      why
    case Client.Response{status, headers, reason, bytes}:
      U32.show(status) ++ " " ++ Http.body_text(bytes)
```

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http
import ezhttp@0.35.0.0/src/client.bend as Client
import ezhttp@0.35.0.0/src/body.bend as Body

def main() -> IO(Client.Response):
  Http.http.get("https://example.com/")

def authed() -> IO(Client.Response):
  Http.http.get_with("https://example.com/api", [Http.bearer("token")])

def create() -> IO(Client.Response):
  Http.http.put("https://example.com/items", Body.Plain{"hello"})
```
<!-- x-release-please-end -->

`http.get_opts(url, headers, timeout_ms, follow)` is a GET with a timeout in
milliseconds that bounds the connect, the TLS handshake and every send and
receive on its own (as httpx's does; name resolution is not bounded; a
timeout of 0 is 1 ms). Every
other client function keeps its 60 s. Every client function stops reading as
soon as the response is complete by its framing (RFC 9112 §6.3: no body for
HEAD, 204 and 304, else chunked, else `Content-Length`), so a server that
keeps the connection open after a whole response is not waited on; only a
response with none of those framings is read until the server closes. A timeout comes back as `Err` with a
reason starting `timed out: `, and `http.timed_out(r)` tells it apart from
other failures. With `follow` set it follows 301, 302, 303, 307 and 308 for up
to 10 hops. Each hop is a GET with the same timeout and headers. A
`Location` is resolved against the current URL as RFC 3986 §5.2 resolves a
reference: an absolute `http(s)://` URL is taken as it is, `//host/...` keeps
the scheme, an absolute path keeps the scheme, host and port, and a query or
a relative path such as `web/` is merged with the current path, dot segments
removed. An empty `Location`, a fragment, or another scheme ends the chain.
Once a hop leads to another scheme, host or port, `Authorization`, `Cookie`,
`Proxy-Authorization` and `Host` are left out from there on
([laws/CredentialsStayWithTheirOrigin.bend](laws/CredentialsStayWithTheirOrigin.bend));
only a host's own move from `http` on port 80 to `https` on port 443 keeps
them. A token in a header of any other name, such as `X-Api-Key`, goes along,
so follow redirects with one only from hosts you trust with it. To send a
credential to another origin, leave `follow` unset, read the `Location`
yourself and ask again. The client and redirect guarantees under
[laws/](laws/) state this (such as
[laws/RedirectsFollowLocation.bend](laws/RedirectsFollowLocation.bend)). They
are new after ezhttp 0.10.0.

```
def probe(url: String) -> IO(Client.Response):
  Http.http.get_opts(url, [], 5000, True{})
```

`http.request_opts(method, url, headers, body, timeout_ms, follow)` is the
same for any method, and `http.post_opts`, `http.put_opts` and
`http.delete_opts(url, headers, body, timeout_ms)` are it for POST, PUT and
DELETE. Only a GET follows redirects: any other method answers a redirect as
its response (no 303-to-GET).

### Asking one server for many things

Every function above opens a connection of its own and closes it. For HTTPS
that is a name lookup and two handshakes before the request goes out, which
is most of the wait for a small file. A pool keeps connections open between
GETs:

```
def names(pool: Pool.Pool, url: String) -> IO(Client.Response):
  Http.http.pool_get(pool, url, [], 5000)

def main() -> IO(Client.Response):
  do IO<Client.Response>:
    +pool : Pool.Pool <- Http.http.pool(8)
    _one : Client.Response <- names(pool, "https://example.com/one")
    names(pool, "https://example.com/two")
```

`Pool` is `src/pool.bend`. `http.pool(room)` keeps at most `room`
connections waiting. Forks can share one pool: each GET takes a waiting
connection or opens a new one, so a pool never makes a request wait. Only
GETs go over a pool, because a server may close a waiting connection just as
a request goes out on it, and a GET can safely be sent again. That happens
at most once, on a new connection, and only when nothing of an answer had
arrived
([laws/KeptRequestAskedAgainOnce.bend](laws/KeptRequestAskedAgainOnce.bend)).
A connection is used again only for the same scheme, host and port
([laws/KeptConnectionIsOneServers.bend](laws/KeptConnectionIsOneServers.bend)),
and only when the response before it was read to its exact end
([laws/KeptOnlyWhenReadExactly.bend](laws/KeptOnlyWhenReadExactly.bend)). A
chunked response ends its connection for now. Redirects are not followed. A
pool works best with one server; give each its own. `http.pool_close(pool)`
closes the waiting connections, which a program that is about to end need
not do.

Every request carries `Host`, `User-Agent: ezhttp`, `Accept: */*`,
`Connection: close` (over a pool, `Connection: keep-alive`) and, for a
non-empty body, `Content-Length`. A header you
pass whose name (compared case-insensitively) is `Host`, `User-Agent` or
`Accept` replaces that default, so a server sees one `User-Agent`, yours.
`Connection` and `Content-Length` are not overridable: yours are dropped,
since the client decides what becomes of the connection and computes the
length from the body. Every other header is sent as you gave it, in order
([laws/RequestHeaderFieldsOrdered.bend](laws/RequestHeaderFieldsOrdered.bend)).

A request that would not stand on its lines is not sent, and comes back as
`Err` with a reason starting `not sent: `. That is a header value holding a
CR, LF or NUL (a token read from a file with its newline, say), a header name
or method that is not a token, or a URL holding a space or a control
character, or naming no host. So text you put in a URL or a header cannot add
a header or a second request
([laws/UnsafeRequestNotSent.bend](laws/UnsafeRequestNotSent.bend)).
Percent-encode a URL's parts with `quote_path` and `quote_component`.

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http
import ezhttp@0.35.0.0/src/client.bend as Client
import ezhttp@0.35.0.0/src/http.bend as Msg
import ezhttp@0.35.0.0/src/body.bend as Body

def ingest(url: String, json: String) -> IO(Client.Response):
  Http.http.post_opts(url,
    [Msg.H{"User-Agent", "my-app/1"}, Msg.H{"Content-Type", "application/json"}],
    Body.Plain{json}, 10000)
```
<!-- x-release-please-end -->

A body is text (`text_body`, sent as its UTF-8) or octets (`octets_body` of
a bend-kit-bytes `Bytes`, or `octets_list_body` of a list of values 0 to 255),
sent byte for byte after the request head, with `Content-Length` counting
them ([laws/OctetBodiesSentUnchanged.bend](laws/OctetBodiesSentUnchanged.bend)),
so binary uploads reach the server unchanged. `form_body(boundary, parts)` builds a
`multipart/form-data` body (RFC 7578) from `form_field(name, value)` and
`form_file(name, filename, content_type, bytes)` parts: it answers the
`Content-Type` value to send and an octet body, or refuses a boundary that is
not 1 to 70 of `A-Z a-z 0-9 - _ .`, one whose `--boundary` occurs in a part's
content, and a file content type holding CR or LF
([laws/FormRefusesBadRequests.bend](laws/FormRefusesBadRequests.bend)). Names
and filenames have `"`, CR and LF written as `%22`, `%0D` and `%0A`. A file's
content is `Bytes` (bend-kit-files' `read_bytes`, for example) and is sent
unchanged; the builder searches it for the delimiter with `Bytes.find`.

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http
import ezhttp@0.35.0.0/src/client.bend as Client
import ezhttp@0.35.0.0/src/http.bend as Msg
import ezhttp@0.35.0.0/src/form.bend as Form
# x-release-please-end
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes

def upload(url: String, key: String, f: Form.Form) -> IO(Client.Response):
  match f:
    case Form.NoForm{why}:
      IO.pure(Client.Response, Client.Err{why})
    case Form.Form{ctype, body}:
      Http.http.post_opts(url, [Msg.H{"Content-Type", ctype}, Http.bearer(key)],
        body, 120000)

def transcribe(url: String, key: String, wav: Bytes.Bytes)
  -> IO(Client.Response):
  upload(url, key, Http.form_body("ezhttp-whisper-7d1f",
    [Http.form_field("model", "whisper"),
     Http.form_file("file", "audio.wav", "audio/wav", wav)]))
```

The client reads a response with its request's method in mind
([laws/InterimResponsesSkipped.bend](laws/InterimResponsesSkipped.bend)): interim
1xx responses such as `100 Continue` are skipped, and a
response to HEAD, or with a 1xx, 204 or 304 status, has an empty body
whatever its `Content-Length` or `Transfer-Encoding` say.
`parse_response_to(method, raw)` is that reading; `parse_response(raw)` does
not know the method and frames every body by its fields.

### Server

`http.serve(handle, host, port, limit)` listens on `host` (`"127.0.0.1"` for
loopback only, `"0.0.0.0"` for every interface), accepts connections, and
serves each one on its own fork: it parses one request, calls a pure handler,
and writes one response (`Connection: close`). Connections overlap, so a slow
handler does not hold up the next client (20 concurrent requests to a 0.5 s
handler take 0.5 s). It stops accepting after `limit` connections and returns
once they are all closed. `http.serve_once(handle, host, port)` stops after a
single client. No TLS for the server. A request that does not parse is
answered `400` with its reason and never reaches the handler. A CR, LF or NUL
in a header your handler answers with is written as a space, so a `Location`
made from the request cannot add a header
([laws/ReplyFieldsKeepTheirLine.bend](laws/ReplyFieldsKeepTheirLine.bend)). A
response to HEAD, and a 204 or 304, is written with an empty body. The request reaches
the handler as text (decoded from the octets that arrived as UTF-8).

A client has 60 s, and 2 ms more for each octet, to send its request, and
again to take each 64 KiB of its reply, so one that sends nothing, sends an
octet now and then or stops reading does not hold a connection for ever, and
one that keeps up 500 octets a second is never cut off. A request that is late
is answered `408`; a client that sent nothing is closed without an answer
([laws/ClientsGetBoundedTime.bend](laws/ClientsGetBoundedTime.bend)). The time
your handler takes is not counted. `http.serve_opts` below sets the 60 s. There
is no limit on the size of a request.

A connection that fails (a failed accept, recv or send, such as a client resetting
mid-request) is closed and logged to stderr as one line, `ezhttp: <phase>: <why>`; it
counts toward `limit`. The server guarantees under [laws/](laws/) state this (such
as [laws/BadRequestAnswers400.bend](laws/BadRequestAnswers400.bend)), and
`src/server.bend` says what is trusted rather than proved.

`http.serve_with(~C, handle, ctx, host, port, limit, max)`,
`http.serve_io_with` and `http.serve_forever_with` take a context value
`ctx: C` that every call of the handler gets, and a concurrency limit `max`
(0: none). Their handler takes `(ctx, req)`, where `req` is a `Server.Req`:
the request as text and `bytes`, its body's octets exactly as they arrived.
It answers a `Server.Answer`: `text_reply(status, headers, body)` (UTF-8),
`octets_reply(status, headers, bytes)` (packed octets written unchanged), or
`stream_reply(status, headers, chan)`, written chunked as a producer sends
`Bytes` on the channel, until it closes the channel, so a large reply is
written in flat memory. The plain serves are these with a text handler.

`http.serve_opts(~C, handle, ctx, host, port, limit, max, wait_ms)` and
`http.serve_forever_opts` (the same without `limit`) are `http.serve_io_with`
and `http.serve_forever_with` that also say how long a client gets: `wait_ms`
in place of the 60000 the others give, 0 for no limit.

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http
import ezhttp@0.35.0.0/src/server.bend as Server
import ezhttp@0.35.0.0/src/http.bend as Msg
# x-release-please-end

# echo the body back byte for byte, with the context in a header
def echo(tag: String, req: Server.Req) -> Server.Answer:
  Server.Req{method, target, headers, body, bytes} = req
  Http.octets_reply(200, [Msg.H{"X-Tag", tag}], bytes)

def main() -> IO(Unit):
  Http.http.serve_with(~String, ~echo, "v1", "127.0.0.1", 8080, 1000, 64)
```

A handler that needs IO (a file, a subprocess, an upstream call) goes to
`http.serve_io(handle, host, port, limit)`, with `handle: Msg.Request -> IO(Msg.Reply)`.
`http.serve_forever(handle, host, port)` is the same with no limit, for a long-running
service; it is `@unsafe` recursion, so a program calling it is not proof-clean.

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http
import ezhttp@0.35.0.0/src/http.bend as Msg
# x-release-please-end

def handle(req: Msg.Request) -> Msg.Reply:
  match req:
    case Msg.Bad{why}:
      Msg.Reply{400, [], why}
    case Msg.Request{method, target, headers, body}:
      Msg.Reply{200, [], "ok"}

def main() -> IO(Unit):
  Http.http.serve(handle, "127.0.0.1", 8080, 1024)
```

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http
import ezhttp@0.35.0.0/src/http.bend as Msg
# x-release-please-end

def handle(req: Msg.Request) -> IO(Msg.Reply):
  match req:
    case Msg.Bad{why}:
      IO.pure(Msg.Reply, Msg.Reply{400, [], why})
    case Msg.Request{method, target, headers, body}:
      IO.bind(Unit, Msg.Reply, IO.print("served " ++ target),
        _u => IO.pure(Msg.Reply, Msg.Reply{200, [], "ok"}))

def main() -> IO(Unit):
  Http.http.serve_io(handle, "127.0.0.1", 8080, 1024)
```

Cookies, `Cache-Control`, and CORS are pure helpers on the same messages.

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http
import ezhttp@0.35.0.0/src/http.bend as Msg
import ezhttp@0.35.0.0/src/cookie.bend as Cookie
import ezhttp@0.35.0.0/src/cors.bend as Cors

def authed() -> Msg.Header:
  Http.basic("user", "pass")

def jar() -> Msg.Header:
  Http.cookie_header([Cookie.cookie.new("a", "b")])

def cacheable(value: String) -> Bool:
  Http.fresh(value, 0n)

def cross(cfg: Cors.Cfg, req: Msg.Request, reply: Msg.Reply) -> Msg.Reply:
  Http.cors_reply(cfg, req, reply)
```
<!-- x-release-please-end -->

```
import ezjson@1.5.0.0/main.bend as Ezjson
import ezjson@1.5.0.0/src/value.bend as Value

def read.of(got: Maybe<&2, Value.Json>) -> Maybe<&2, String>:
  match got:
    case None{}:
      None{}
    case Some{j}:
      Ezjson.as_str(j)

def read(text: String) -> Maybe<&2, String>:
  read.of(Ezjson.parse(text))
```

`quote_path` and `quote_component` percent-encode text for a URL (RFC 3986
§2.1) the way Python's `urllib.parse.quote(s)` and `quote(s, safe="")` do:
unreserved characters stay, every other character becomes `%XX` per UTF-8
byte in upper-case hex, and `/` stays in a path but is `%2F` in a component.
The percent-encoding guarantees under [laws/](laws/) state this (such as
[laws/QuoteKeepsUnreserved.bend](laws/QuoteKeepsUnreserved.bend)). They are
new after ezhttp 0.9.0.

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http

def search(q: String) -> String:
  "https://example.com/search?q=" ++ Http.quote_component(q)
```
<!-- x-release-please-end -->

`html_escape` escapes text for HTML as markupsafe and Jinja's autoescape do:
`&`, `<`, `>`, `"` and `'` become `&amp;`, `&lt;`, `&gt;`, `&#34;` and
`&#39;`, and every other character stays
([laws/HtmlEscapesFiveChars.bend](laws/HtmlEscapesFiveChars.bend)). It is new
after ezhttp 0.10.0.

`unquote` and `unquote_plus` percent-decode text the way Python's
`urllib.parse.unquote` and `unquote_plus` do: `%XX` (either case) becomes a
byte, an escape that is not two hex digits stays as written, characters
outside ASCII stay, and the bytes are read as UTF-8 with U+FFFD for each
ill-formed part (Python's `errors="replace"`). `quote_plus` is
`quote_component` with a space as `+`. `urlencode(pairs)` and
`parse_query(text)` write and read `application/x-www-form-urlencoded` query
strings as `urlencode` and `parse_qsl(text, keep_blank_values=True)` do: a
pair is `(name, value)`, `parse_query` keeps every pair in order (duplicates
and blank values included), and `query_get(pairs, name)` answers the last
value for a name (the query-string guarantees under [laws/](laws/), such as
[laws/ParseQuerySplitsPairs.bend](laws/ParseQuerySplitsPairs.bend)). They are
new after ezhttp 0.14.0.

`target_path(target)` and `target_query(target)` are the two parts of a
request's target, cut at its first `?`: `/search` and `q=a%20b` of
`/search?q=a%20b`, both as written, and an empty query when there is none
([laws/TargetSplitsAtQuery.bend](laws/TargetSplitsAtQuery.bend)). A handler
that compares the whole target to `/search` misses the request with a query.

<!-- x-release-please-start-version -->
```
import ezhttp@0.35.0.0/main.bend as Http

def page(target: String) -> Maybe<&2, String>:
  Http.query_get(Http.parse_query(Http.target_query(target)), "page")

def link(q: String) -> String:
  "/search?" ++ Http.urlencode([("q", q), ("page", "2")])
```
<!-- x-release-please-end -->

`html_unescape` turns character references back into characters as Python's
`html.unescape` does: decimal and hex numeric references with the HTML
Standard's replacements, and all 2231 of its named references (the legacy
ones also without `;`, read by longest match). It undoes `html_escape`
([laws/UnescapeUndoesEscape.bend](laws/UnescapeUndoesEscape.bend)).
`cookie_from_set_cookies(values)` and
`cookie_from_headers(headers)` give the `Cookie` header value to send back
after `Set-Cookie` fields: each one's `name=value` (RFC 6265 §5.2), no
attributes, a later cookie with the same name replacing the earlier one's
value in place, joined by `; ` (§5.4)
([laws/CookieHeaderEchoesStore.bend](laws/CookieHeaderEchoesStore.bend)). Both
are new after ezhttp 0.14.0.

`parse_cookie` reads a `Set-Cookie` field value. `set_cookie` writes one.
`cache_control` reads `no-store`, `no-cache`, `max-age`, `public`, and
`private`. `cors_reply` answers a simple request or an OPTIONS preflight from
`allow_origins`, methods, headers, credentials, and `max_age`. Credentials
never pair with `Access-Control-Allow-Origin: *`.

## Compliance

Each guarantee is one file under [laws/](laws/), its prose on top and its
laws under it, proved by the file of the same name under [proofs/](proofs/);
`LAWS.bend` and `PROOF.bend` only import them (`bend PROOF.bend` prints
`ALL PROOFS CHECK`). What ezhttp trusts rather than proves is said on the
code that assumes it. `main.bend` and
`src/client.bend` reach the wire effect, so no law file imports them: the
laws are stated on the pure definitions under `src/`, and each re-export in
`main.bend` that bolt's `coverage` rule (an error) would flag carries a
`# noqa: L001` naming the definition it re-exports. The laws target:

- [RFC 3986](https://www.rfc-editor.org/rfc/rfc3986) URI: scheme before the
  first colon and lowercased (§3.1), `hier-part` requiring `//` (§3),
  userinfo stripped from the authority, last `@` wins (§3.2.1), IPv4 host,
  or IPv6 in brackets (§3.2.2), explicit port up to 65535, or the scheme's
  when the URL names none, and any other port refused (§3.2.3), path always
  absolute, trailing slash kept (§3.3), query kept including a later `?`,
  fragment dropped even when it holds `?` (§3.4, §3.5), default ports 80 / 443. Percent-encoding: unreserved characters
  (§2.3) written as themselves, everything else as `%XX` per UTF-8 byte
  (RFC 3629 §3), upper-case hex (§2.1).
- [RFC 2818](https://www.rfc-editor.org/rfc/rfc2818) HTTP over TLS: scheme
  `https` selects the TLS wire path and port 443. The TLS handshake itself
  is bend-kit-wire's.
- [RFC 9110](https://www.rfc-editor.org/rfc/rfc9110) HTTP Semantics:
  case-insensitive field names (§5.1), optional whitespace trimmed (§5.5),
  `Host` on every HTTP/1.1 client request, with the port when it is not the
  scheme's default (§7.2), `Content-Length` as an exact octet count, omitted
  when the body is empty, except on POST, PUT and PATCH, which then say
  `Content-Length: 0` (§8.6), the first of a repeated field is the one lookup
  returns (§5.2), safe methods GET / HEAD / OPTIONS (§9.2.1), idempotent
  methods adding PUT / DELETE (§9.2.2), method tokens case-sensitive (§9.3),
  HEAD response body omitted (§9.3.2), PUT / DELETE / OPTIONS request lines (§9.3.4, §9.3.5,
  §9.3.7), reason-phrases for 200, 201, 202, 204, 301, 302, 303, 304, 307,
  308, 400, 401, 403, 404, 405, 408, 409, 410, 413, 415, 422, 429 (RFC 6585
  §4), 500, 501, 502, 503 and 504 (§15). A request that is late is answered 408
  (§15.5.9).
  A 204 or 304 response is written with an empty body (§15.3.5, §15.4.5).
- [RFC 9112](https://www.rfc-editor.org/rfc/rfc9112) HTTP/1.1 Message Syntax
  and Routing: header section ended by a blank line (§2.1), origin-form
  request-target (§3.2.1), `OPTIONS *` asterisk-form (§3.2.4), status-line
  `HTTP/1.1` (§4), `Content-Length` values that disagree, one that is not a
  number of at most 13 digits, and `Content-Length` together with
  `Transfer-Encoding` are rejected, while identical `Content-Length` values
  are that one length, a request with neither has no body, and a message is
  chunked only when `chunked`, the whole word, is the last item of all its
  `Transfer-Encoding` fields, so that a request whose last coding is another
  is rejected and such a response runs to the close (§6.3); a request with
  whitespace between a header name and its colon is rejected, and in a
  response that whitespace is dropped (§5.1); the server also rejects, with a
  400, an HTTP/1.1 request without `Host` and any request with two or with one
  that is not a host and port (§3.2), a request head with a line that starts
  with whitespace (§2.2, obs-fold §5.2), a CR without an LF (§2.2) or a NUL (RFC
  9110 §5.5), and an HTTP/1.0 request with a `Transfer-Encoding` (§6.1);
  chunked bodies including a second non-empty chunk, a chunk-ext, a non-hex chunk
  size or one of more than 11 digits, which is refused, and a size of 0 that
  ends the body before any trailer (§7.1),
  `Connection: close` (§9.6). A body shorter than its `Content-Length` is
  torn (client response) or bad (server request), and so is a chunked body
  that ends before its last chunk (§8). The server reads a request until its
  body has arrived, whether a Content-Length or its chunks frame it, and
  however it is split on the way. Absolute-form is rejected.
  The client skips interim 1xx responses (RFC 9110 §15.2) and reads no body
  for a reply to HEAD or a 1xx, 204 or 304 status (§6.3 item 1).
- [RFC 7578](https://www.rfc-editor.org/rfc/rfc7578) multipart/form-data:
  each part framed by `--boundary` CRLF, its `Content-Disposition: form-data;
  name="…"` line (with `filename="…"` and a `Content-Type` line for a file),
  a blank line, its content and CRLF, closed by `--boundary--` CRLF (§4.1,
  §4.2, §4.4; RFC 2046 §5.1.1); `"`, CR and LF in a name percent-encoded; a
  boundary that occurs in a part is refused.
- [RFC 4648](https://www.rfc-editor.org/rfc/rfc4648) Base64 (§4, §10) and
  [RFC 7617](https://www.rfc-editor.org/rfc/rfc7617) Basic authentication
  (§2): `Authorization: Basic` is Base64 of `user:password` in UTF-8, as
  browsers and curl send it.
- [RFC 6750](https://www.rfc-editor.org/rfc/rfc6750) Bearer (§2.1):
  `Authorization: Bearer` plus a token with no whitespace.
- [RFC 6265](https://www.rfc-editor.org/rfc/rfc6265) cookies: `Set-Cookie`
  name=value and attributes Expires, Max-Age, Domain, Path, Secure, HttpOnly,
  SameSite (§4.1.1, canonical Lax / Strict / None; anything else is dropped),
  domain-match and path-match (§5.1.3, §5.1.4), the `Cookie` request header
  joined by `; ` (§5.4). An empty cookie-name is rejected. A Max-Age of 0 or
  below, such as `-1`, means the cookie has expired, and one that is not a
  number is ignored (§5.2.2). Domain is stored lowercase without a leading `.`,
  and ignored when empty (§5.2.3). A Path that does not start with `/` is the
  default-path (§5.2.4). `Secure` and `HttpOnly` count whatever value they come
  with (§5.2.5, §5.2.6). Expires is stored and not compared to a clock.
  SameSite is stored; there is no browsing context to suppress a cross-site
  send.
- [RFC 9111](https://www.rfc-editor.org/rfc/rfc9111) HTTP Caching: `max-age`
  freshness, including `max-age=0` stale (§4.2.1), `Cache-Control` directives
  `no-store`, `no-cache`, `max-age`, `public`, `private` with case-insensitive
  names (§5.2). An unrecognized directive such as `s-maxage`, and a
  non-digit `max-age`, are ignored. `Expires` is recorded beside
  Cache-Control (§5.3). This is not a shared cache.
- [Fetch CORS protocol](https://fetch.spec.whatwg.org/#cors-protocol):
  `Access-Control-Allow-Origin`, `Access-Control-Allow-Methods`,
  `Access-Control-Allow-Headers`, `Access-Control-Allow-Credentials`,
  `Access-Control-Max-Age`, `Access-Control-Expose-Headers`, and the request
  headers `Origin`, `Access-Control-Request-Method`,
  `Access-Control-Request-Headers`. A small allow-list answers a simple
  request and an OPTIONS preflight. Requested header names are matched
  case-insensitively. A refused origin, method, or header is a 400 preflight.
  Credentials never emit `*`.

Not claimed: HTTP/2 (RFC 9113), HTTP/3 (RFC 9114), a TLS handshake in the
server, multipart bodies, pipelining, trailers, 1xx / `Expect`, a shared
cache or IMF-fixdate arithmetic, a full cookie jar (public suffix, eviction,
the Expires clock, SameSite cross-site suppression), `allow_origin_regex`,
IPv6 zone identifiers, absolute-form request-targets, and unfolding
obs-fold (a request with it is rejected, and in a response the folded line is
not joined to its field). Userinfo is stripped, not turned into
`Authorization`.
