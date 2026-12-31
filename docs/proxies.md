# Behind a proxy

A server on ezhttp speaks plain HTTP/1.1, so it usually has nginx, HAProxy or
Caddy in front of it for TLS. These are configs for each, with two instances of
a server on ports 8000 and 8001 and the proxy on 8080. Leave out the second one
if there is only one. They were run on one Linux machine with nginx 1.30.9,
HAProxy 3.5.2 and Caddy 2.11.9, without TLS.

## What to get right

1. **The proxy must give up an idle connection before ezhttp does.** ezhttp
   closes one after 75 seconds. A request sent on it in that instant gets no
   reply, and the proxy answers 502 or drops the client's connection. nginx and
   Caddy need their idle time below 75 s (Caddy's own default is 2 minutes).
   HAProxy has no such setting, see below.
2. **Allow the same size of body.** nginx refuses more than 1 MB unless told
   otherwise.
3. **Take an instance out of the proxy before you stop it.** See
   [Stopping](#stopping).

## nginx

Without the three keepalive lines (`keepalive`, `proxy_http_version` and
`Connection`) nginx 1.30.9 opened a new connection for every request.

```nginx
upstream app {
  server 127.0.0.1:8000;
  server 127.0.0.1:8001;
  keepalive 32;
  keepalive_timeout 60s;            # below ezhttp's 75 s
}
server {
  listen 8080;
  client_max_body_size 2m;          # the server's body_max
  location / {
    proxy_pass http://app;
    proxy_http_version 1.1;
    proxy_set_header Connection "";
    proxy_set_header Host $host;
  }
}
```

## HAProxy

```haproxy
global
  stats socket unix@haproxy.sock level admin

defaults
  mode http
  timeout connect 5s
  timeout client 60s
  timeout server 60s
  option http-server-close          # keep no connection to the server
  option http-no-delay              # send a stream's chunks as they come
  option redispatch
  retries 3
  retry-on conn-failure empty-response

frontend web
  bind :8080
  default_backend app

backend app
  http-request disable-l7-retry if ! { method GET HEAD PUT DELETE OPTIONS }
  server a 127.0.0.1:8000 check
  server b 127.0.0.1:8001 check
```

HAProxy can keep a connection to the server from one request of a client to the
next, and nothing limits how long it may be idle so that it is always given up
in time (`pool-purge-delay` did not). `option http-server-close` opens a new one
for each request, which costs a TCP handshake. Without that line they are kept:
then a GET that meets a closing connection is sent again, by the two retry
lines, and a POST still fails. `disable-l7-retry` keeps a POST from being sent
twice.

Without `option http-no-delay` small chunks of a stream arrived up to 0.2 s late.

## Caddy

```caddyfile
:8080 {
  reverse_proxy 127.0.0.1:8000 127.0.0.1:8001 {
    lb_policy round_robin
    lb_try_duration 5s              # try again while a server is away
    transport http {
      keepalive 60s                 # below ezhttp's 75 s
    }
  }
}
```

## Stopping

On `SIGTERM` ezhttp answers what it has begun and ends
([Stopping](reference.md#stopping)), but a proxy that still sends to it can meet
a connection as it closes. With the instance taken out first, 10 stops under
load lost no request to the server with any of the three:

1. Take it out. nginx: delete its `server` line and `nginx -s reload`. Caddy:
   delete its address and `caddy reload`. HAProxy:
   `echo "set server app/a state drain" | socat stdio unix-connect:haproxy.sock`
2. Wait longer than your slowest request.
3. Send `SIGTERM`, start the new one, and put it back.

A reload of nginx or Caddy closes the kept connections of its clients, and a
request that is on its way on one is lost: about 85 in 11,700 requests here. A
browser sends such a request again when it is safe to.

## What was measured

Stops under 18 clients sending without pause, 10 stops each, 5 ms of delay
added to each direction. A third of the requests were POSTs. Requests that
failed, of 4,000 to 12,000 in a cell:

| | nginx | HAProxy | Caddy |
| :-- | --: | --: | --: |
| Two instances, only `SIGTERM` | 2 | 1 | 1 |
| Two instances, taken out first | 0 | 0 | 0 |
| One instance, restarted at once | 702 | 14 | 2 |

HAProxy and Caddy hold a request while the one instance starts again. nginx
without a second server can't, and answers 502. With HAProxy and Caddy what
failed were POSTs, which they do not send twice. These leave out the client
connections lost to the reload itself (see above). Without
`lb_try_duration`, Caddy kept sending to the stopped instance: 2,901 failed with
two instances and 777 with one.

A request that arrived one round trip before ezhttp's idle time ran out, on a
connection the proxy had kept too long, failed: with that time shortened to 2 s
to be able to hit it, and requests sent around it, 16 of 80 POSTs failed
through nginx or Caddy left at 60 s, and none with their time at 1 s. nginx and
Caddy sent the GETs again. In real use few requests arrive that close to 75 s.

## What passed through all three unchanged

Kept connections (200 requests of one client over two connections to the two
servers, with the configs that keep them), `HEAD`, `204`, `304`, streamed
replies, a 5 MB reply, a chunked request body, and `Expect: 100-continue`.
Caddy removes the `Content-Length` of a `304`. A client that goes away half way
leaves a line in the server's log and nothing else.

A slow request body is the proxy's to wait for with nginx, which takes all of it
before it calls the server. HAProxy and Caddy pass it on as it comes, so the
server's `wait_ms` applies: a 35 s pause in a body got `408` with `wait_ms`
30000.
