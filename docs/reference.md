# ezhttp reference

Shared types cover both client and server: `Header`, structured `Request` / `Reply` (status or method, headers, body). Bodies are empty, UTF-8 text, or packed octets (`bend-kit-bytes` `Bytes`). The hub package is HTTP alone; `src/json.bend` is an optional helper in the repo that pairs with [ezjson](https://github.com/Emerging-Patterns/ezjson).

## Client

`http.get`, `http.head`, `http.post`, `http.put`, `http.delete`, and `http.options` return a structured `Client.Response` or `Client.Err{why}`.

- `Response` holds `status`, `headers`, `reason`, and `bytes` (packed raw octets; linear value — match once). Decode UTF-8 text with `Http.body_text(bytes)`.
- Auth helpers: `Http.bearer("token")` and `Http.basic("user", "pass")`.
- Sockets, TLS, and DNS use `bend-kit-wire` and `bend-kit-dns`. HTTPS verifies certificates and hostnames via OpenSSL 3 (`BEND_LIBSSL` overrides `libssl.so.3` location). Requests under `IO.fork` run concurrently.
- Requests with invalid URLs, schemes other than `http`/`https`, invalid ports, CR/LF/NUL in headers, or non-token header names/methods are refused (`Err{"not sent: ..."}`) without touching the network.

### Timeouts and redirects

`http.get_opts(url, headers, timeout_ms, follow)` bounds connect, TLS handshake, and each send/recv individually (default is 60s for non-`_opts` functions). Check timeouts with `http.timed_out(r)`. With `follow = True{}`, GET follows 301/302/303/307/308 up to 10 hops, resolving relative `Location` headers per RFC 3986 §5.2 and stripping `Authorization`, `Cookie`, `Proxy-Authorization`, and `Host` on cross-origin hops (except `http:80` → `https:443` on the same host).

`http.request_opts`, `http.post_opts`, `http.put_opts`, and `http.delete_opts` expose the same options for other methods (only GET follows redirects).

### Connection pooling

Reuse connections across GETs to the same origin with `src/pool.bend`:

```bend
def main() -> IO(Client.Response):
  do IO<Client.Response>:
    +pool : Pool.Pool <- Http.http.pool(8)
    _one : Client.Response <- Http.http.pool_get(pool, "https://example.com/one", [], 5000)
    Http.http.pool_get(pool, "https://example.com/two", [], 5000)
```

`http.pool(room)` keeps up to `room` idle connections and is safe to share across forks. Idle connections are retried once if closed before any response bytes arrive. Close waiting connections early with `http.pool_close(pool)`.

### Bodies and multipart forms

- Text body: `Body.Plain{text}` / `text_body`
- Octet body: `octets_body(bytes)` / `octets_list_body(list)`
- Multipart form (RFC 7578): `form_body(boundary, parts)` with `form_field(name, value)` and `form_file(name, filename, content_type, bytes)`. Refuses invalid boundaries or boundaries appearing inside part content.

**The JavaScript build takes a reply head of 8192 octets at most** (status line and header fields, before the blank line): a longer one is `Client.Err`, and the rest of it is not read. It walks a head with calls that use up its stack, which a head of about 18,000 octets ran out of, ending the program. The C build has no such limit.

## Server

- `http.serve(handle, host, port, limit)` — serves each connection on its own fork, stops after `limit` connections (`http.serve_once` serves one request on one connection).
- `http.serve_io(handle, host, port, limit)` / `http.serve_forever(handle, host, port)` — IO handlers (`Msg.Request -> IO(Msg.Reply)`).
- `http.serve_with(~C, handle, ctx, host, port, limit, max)` (plus `serve_io_with`, `serve_forever_with`) — pass a context `ctx: C` and concurrency cap `max` (`0` = unlimited). Handlers take `(ctx, Server.Req)` (including raw `bytes`) and return `Server.Answer`:
  - `Http.text_reply(status, headers, body)`
  - `Http.octets_reply(status, headers, bytes)`
  - `Http.stream_reply(status, headers, chan)` (chunked streaming in flat memory, or, to an HTTP/1.0 client, the octets as they are, ended by closing the connection; when the client is lost, or the reply has no body, the server closes `chan`, and `Chan.send` answers `Fail`)
- `http.serve_octets` / `http.serve_forever_octets` — as `serve_opts`, for handlers that take `(ctx, Server.Raw)`: method, target, headers and the body's octets, whose text is made only when the handler asks for it (`Http.body_text(bytes)`). `json.parse_octets(bytes)` of `src/json.bend` reads JSON from them with no text in between.
- `http.serve_opts` / `http.serve_forever_opts` — customize how long a client gets to send a request, and again to take its reply (`wait_ms`, default 60000 ms, plus 2 ms per octet; 0 = unlimited).

Malformed requests are answered `400` before reaching the handler. So is a method that is not a token (RFC 9110 §9.1), one holding `:`, `(` or a control character for one. A request line or a status line is never read as a header field, whatever it holds. A target in absolute-form (`GET http://host/path?q`, RFC 9112 §3.2.2) is taken: the handler is given `/path?q`, and a `Host` of the URI's authority in place of the one sent. A client that sends `Expect: 100-continue` before a body gets `100 Continue` as soon as the head has arrived, before the handler is called. Slow clients exceeding the bounded timeout receive `408` (or are closed if silent). Header values containing CR/LF/NUL are sanitized to spaces. A request's head (request line, header fields and blank line) over 65536 octets is answered `431` and the connection closed, and so is a chunked body with a chunk-size line, or a last chunk with its trailers, over that. This limit is not configurable. **The JavaScript build takes less:** it answers `414` to a request line over 4096 octets and `431` to a head over 8192, because it walks a request's text with calls that use up its stack, and with Bun's default stack a request line of about 9750 octets or a head of about 17800 ends the server. Both of `ulimit -s 65532` and `BUN_JSC_maxPerThreadStackUsage=40000000` give it more stack, but do not raise the two limits. **On the JavaScript build a `body_max` is needed, 65536 at most:** a handler that walks a large body can use up the stack and end the server, and a body of very many chunks takes seconds, with every other request waiting. At 65536 every body tried leaves `ezhttp` itself alive; a `thalia` app needs 16384, since arrays nested about 18,000 deep (37 kB) end it. A request's body has **no limit by default**: a server that reads bodies from clients it does not trust should set one with `http.serve_forever_octets_within(~C, ~handle, ctx, host, port, max, wait_ms, body_max)`. A body of more than `body_max` octets on the wire (chunk framing and trailers count) is answered `413` and the connection closed: at once when `Content-Length` says more (and no `100 Continue` is sent), else as soon as more has arrived. `0` is no limit. Only this octets serve takes one.

### A server open to the public

Set both limits: `http.serve_forever_octets_within(~C, ~handle, ctx, host, port, max, wait_ms, body_max)` with a `max` and a `body_max` that are not `0`. With `max` at `0` only the open-file limit bounds how many connections are served at once, and each may hold a head of 65536 octets and, with `body_max` at `0`, a body of any size. What a connection holds, at most:

| | in memory |
| :-- | :-- |
| a head that has not ended | about twice its octets, 64 kB at least |
| a head that has arrived, while its body does | about 50 bytes an octet: 3 MB for one of 60000 octets, little for a usual one |
| a body with a `Content-Length` | about twice its octets |
| a chunked body | about three times its octets |

So `max` × (3 MB + 3 × `body_max`) bounds what requests can make the server hold; text made of a body by the handler comes on top. Run it under a memory limit that restarts it too.

### The server's own replies

A `400`, `408`, `413`, `414` or `431` is written by the server itself, with no field of its own. `http.serve_forever_octets_adorned(~C, ~handle, ~adorn, ctx, host, port, max, wait_ms, body_max)` and `http.serve_octets_adorned(~C, ~handle, ~adorn, ctx, host, port, limit, max, wait_ms)` give each of them to `adorn(headers, reply)` first, to add fields (CORS ones, say) or to change the body. `headers` are the request's, or none when the server has none to give: for a `431`, a head that never ended, a `414` or `431` of the JavaScript build's limits, and a `400` for most requests with no body that arrived alone. The status stays the server's, and so does the framing: a `Content-Length`, `Connection` or `Transfer-Encoding` that `adorn` gives is left out, as is a field whose name is not a token, and the connection ends as it did.

### Persistent connections

A connection serves one request after another (RFC 9112 §9.3). Requests sent without waiting for the replies are answered in order.

- An HTTP/1.1 connection goes on until a request or a reply says `Connection: close`; an HTTP/1.0 one only when the request says `Connection: keep-alive`. Each reply says which it is.
- A connection ends after a `400`, `408`, `413` or `431`, after a request whose end could be read in more than one way (two `Content-Length` fields, a chunk extension, a trailer), and after a reply that sets its own `Content-Length` or `Transfer-Encoding`.
- An idle connection is closed after 75 seconds, whatever `wait_ms` is. `http.idle.within(ms)`, called before serving, names another time, counted from the last reply; a request that has begun has `wait_ms`, as before. It holds for every serve that starts afterwards, and for connections served with `server.conn` from then on. With `http.idle.within(0)` no connection is kept: each reply says `Connection: close` and ends it, and requests a client sent behind the first are not answered. Over 2147483647 (about 24 days) is taken as that.
- To end a connection the server says so in its last reply, ends its side, and reads and drops what the client still sends until the client closes, so that closing cannot reset the connection with the reply still on the way (RFC 9112 §9.6). It waits at most 1 s for more, and 5 s in all: a client that does not close holds its place that long. The exception is closed at once: a client whose own request said it sends no more (`Connection: close`, or HTTP/1.0 without `keep-alive`), after a handler's reply of under 65536 characters or octets, with nothing more of its own waiting.
- `limit` counts connections, not requests. The last one is closed after its first reply, the others after their next reply or once they are idle.
- With `max`, a connection goes on only while a slot is free, so that idle connections do not keep new clients out. With `max` 1 each connection carries one request.
- The server says how long a reply is, and it alone: a handler's `Content-Length` and `Transfer-Encoding`, in any letters, are not written (the connection still ends after a reply that had one, as before). A handler that encodes a body itself cannot say so with `Transfer-Encoding`.
- A reply to `HEAD` has no body, and its `Content-Length` is that of the body the handler built. Where that body is empty, a handler that knows the length may say it in its own `Content-Length` (one plain number; two that differ, or anything else, are dropped), and a `304` may likewise. There is none for an empty body without one, for a `204`, or for a stream. A `HEAD` handled through `cors_reply` has none either, unless the handler says one, as that drops the body before the server sees it. A `HEAD` the server refuses itself (`400`, `408`, `413`, `431`) is answered with the head alone too, when its request line is a method, a target and an HTTP/1 version; for a `408`, `413` or `431` the line also has to have arrived up to its end. A JavaScript build's refusal of a head for its size (`414`, `431`) still has its body.

### The log

The server writes a line to stderr for a connection it loses and for an accept that fails, and drops the line when stderr cannot take it. `src/log.bend` has the writer, for a server's own lines: `log.out(line)` writes a line to stdout and `log.err(line)` one to stderr. A line is written whole or not at all, one of more than 4096 octets (512 on macOS) is cut short, and nothing waits for a reader. A full disk, a pipe whose reader has gone or a reader that has stopped loses lines, and the next line that gets through has `log: 3 lines dropped` before it. A terminal that has nearly stopped reading can still make a write wait.

`IO.print` and `IO.print_err` are the runtime's own, and do not do this: the program ends when such a write fails, and it waits, every request with it, while a pipe's reader does not read. Send what a server prints with them to something that stays open and keeps reading, and rotate it before the disk fills. Keep to one of the two on a stream, or lines can come out of order or one inside another.

### Stopping

A serve with no end (`http.serve_forever*`) stops cleanly on `SIGTERM` or `SIGINT`, as PID 1 in a container too: it takes no new connections, answers the requests it has begun, ends the connections that wait for one, says `Connection: close` on the rest, and then returns, so the program can go on (close a database, say) and end with status 0.

- It is on by default, with a limit of 8000 ms, under the 10 s Docker waits before it kills. `http.stop.within(ms)`, called before serving, names another limit; `http.stop.within(0)` turns it off, and signals are left alone.
- A connection that waits for a request is still answered for 100 ms (or the limit, when shorter) and then ended. A request sent just then is lost, which HTTP/1.1 cannot prevent: a client retries an idempotent one (RFC 9112 §9.3.1).
- At the limit every connection still open is shut (a chunked reply cut there lacks its last chunk, so the client can tell), and 500 ms later the serve returns.
- 1 s after the limit the process is ended with status 0 if it still runs: a handler stuck in a loop, one that sleeps on, or work after the serve that takes too long. The line `ezhttp: not stopped in time, ending` says so.
- A second signal ends the process at once, with status 128 plus the signal's number.
- A signal that the program ignores or handles is left alone. A shell ignores `SIGINT` for what it starts with `&`.
- **A load balancer or supervisor should stop sending first**, then signal: take the instance out, wait for that to reach the clients, send `SIGTERM`, and wait longer than the limit before it kills. For nginx, HAProxy and Caddy see [Behind a proxy](proxies.md).
- While the connections already queued are taken, the system still accepts new ones, and they are answered too. The listener ends the moment the queue is empty; a client that connects after that gets "connection refused". A connection that finishes being set up in that very instant is reset. Nothing of its request has been read, so sending it again repeats nothing, though a client sees only the reset and cannot tell it from one that came after a request was read. So under heavy load a stop can reset a request or so: 10 in 270 stops under 50 busy clients on one or two loaded cores, never more than 1 in one stop, and 32 in 120 stops at over 10,000 new connections a second. For a client far away the instant is about one round trip.
- Only Linux stops cleanly. On macOS and in JS builds nothing is caught, and a signal ends the process at once, as before.

The limited serves (`http.serve*` with a `limit`) catch nothing.

What changes for you, if you have a serve with no end on Linux:

- After `SIGTERM` or `SIGINT` the process ends with status 0, where it was killed by the signal. A supervisor that restarts on failure only no longer restarts it, and a shell loop around the server no longer sees Ctrl-C as an interrupt.
- Code after the serve now runs. Until now a serve with no end never came back.
- The process no longer ends at once: it waits for the requests under way, and those over the limit are cut with no reply, or with part of one.
- `http.stop.within(0)` gives the old behaviour.

### Slower after many large requests

A native server gets slower after many large requests; small ones hardly do. One that parses JSON bodies took 30 to 39 ms for a 1 MB body when it had just started and 62 to 161 ms after 500 bodies of 30 to 900 kB in mixed shapes, while a 7-octet body took under 0.1 ms before and after (8 runs on one busy machine). Bend's runtime does not hand freed memory out again in address order, so the pieces of a value come to lie far apart and reading it waits on memory ([Bend issue #1007](https://github.com/bendlang/bend/issues/1007), open).

What helps today:

- A body limit no larger than the app needs ([A server open to the public](#a-server-open-to-the-public)). After 3,000 bodies of at most 64 kB, a 64 kB one took 2.6 to 3.8 ms, up from 1.7 (4 runs).
- A restart now and then, as a new process is fast again. Since 0.56.0 a stop answers the requests the server has begun, up to the stop's limit ([Stopping](#stopping)). With two instances behind a proxy, each [taken out before it is stopped](proxies.md#stopping), 10 stops under load lost no request; stopped without that, 1 or 2 of 4,000 to 12,000 failed.

With systemd, a timer restarts `app.service` each night (give two instances different hours); `systemctl enable --now app-restart.timer` starts it:

```ini
# /etc/systemd/system/app-restart.service
[Service]
Type=oneshot
ExecStart=systemctl try-restart app.service

# /etc/systemd/system/app-restart.timer
[Timer]
OnCalendar=*-*-* 04:00
[Install]
WantedBy=timers.target
```

## In a proof

Bend refuses a proof that loads foreign code. `main.bend` has sockets behind it, so a law or a proof imports the file a type or a function lives in:

| File | What it has |
| :-- | :-- |
| `src/http.bend` | `Request`, `Reply`, `Header` and the parsing of both messages |
| `src/client.bend` | `Response`, `client.timed_out`, `client.text` |
| `src/url.bend`, `src/pct.bend`, `src/qs.bend` | URLs, percent-encoding, query strings |
| `src/body.bend`, `src/form.bend` | request bodies, multipart forms |
| `src/auth.bend`, `src/cookie.bend`, `src/echo.bend`, `src/cache.bend`, `src/cors.bend` | credentials, cookies, caching, CORS |
| `src/html.bend`, `src/unescape.bend` | HTML escaping and character references |

`src/server.bend`, with `Server.Req` and `Server.Answer`, has sockets behind it too: a law can speak of a handler from `Msg.Request` to `Msg.Reply`, not of a `_with` handler.

```bend
import ezhttp@X.Y.Z.0/src/http.bend as Msg

law answers_ok:
  for method: String
  for target: String
  for headers: List<&2, Msg.Header>
  for body: String
  {handle(Msg.Request{method, target, headers, body}) == Msg.Reply{200, [], "ok"} : Msg.Reply}
```

## Helpers

- **URL encoding & queries:** `quote_path`, `quote_component`, `quote_plus`, `unquote`, `unquote_plus`, `urlencode(pairs)`, `parse_query(text)`, `query_get(pairs, name)`, `target_path(target)`, `target_query(target)`.
- **HTML escaping:** `html_escape` (`&`, `<`, `>`, `"`, `'`) and `html_unescape` (numeric + all 2231 HTML named references).
- **Cookies:** `parse_cookie`, `set_cookie`, `cookie_header`, `cookie_from_set_cookies`, `cookie_from_headers`.
- **Caching & CORS:** `cache_control`, `fresh`, `cors_reply` (credentials never emit `Access-Control-Allow-Origin: *`).

## Benchmark

`nix run .#bench` measures ezhttp with [ezjson](https://github.com/Emerging-Patterns/ezjson) beside other servers and writes the table in the README. The routes, the requests and the specifications are those of [web-frameworks](https://github.com/the-benchmarker/web-frameworks); so is every server but [Node's](../bench/web/node.mjs) and [ezhttp's](../bench/web/main.bend). It takes about 6 minutes.

- Each server is one process on one core, and `wrk` keeps 64 connections busy from other cores.
- A server has to meet the specifications before it is measured, and one bad answer stops the run.
- The table has the middle of 5 rounds of 3 seconds, in which the servers take turns. A `≥` means that the server had more than a tenth of its core left.

GitHub [runs it once a day](../.github/workflows/bench.yml) and keeps the table on the branch `benchmark`. A release puts the latest one into the README, `nix run .#bench-latest`, and measures nothing itself.

Another flake can measure its own program so, with `lib.<system>.web` ([bench/web](../bench/web/default.nix)).
