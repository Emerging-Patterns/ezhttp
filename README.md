# ezhttp

HTTP/1.1 client and server for [Bend 2](https://github.com/bendlang/bend), with TLS, connection pooling, multipart forms, cookies, caching, and CORS.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

HTTPS requires OpenSSL 3 at runtime.

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import ezhttp@0.39.0.0/main.bend as Http
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/ezhttp@0.39.0.0>.
<!-- x-release-please-end -->

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/ezhttp
```

## Usage

### Client

<!-- x-release-please-start-version -->
```bend
import ezhttp@0.39.0.0/main.bend as Http
import ezhttp@0.39.0.0/src/client.bend as Client

def show_response(r: Client.Response) -> String:
  match r:
    case Client.Err{why}:
      why
    case Client.Response{status, headers, reason, bytes}:
      U32.show(status) ++ " " ++ Http.body_text(bytes)

def main() -> IO(Unit):
  do IO<Unit>:
    res : Client.Response <- Http.http.get("https://example.com/")
    IO.print(show_response(res))
```
<!-- x-release-please-end -->

### Server

<!-- x-release-please-start-version -->
```bend
import ezhttp@0.39.0.0/main.bend as Http
import ezhttp@0.39.0.0/src/http.bend as Msg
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

## Benchmark

<!-- benchmark -->

Requests per second on one core of GitHub's runner (INTEL(R) XEON(R) PLATINUM 8573C), for the JSON routes of [web-frameworks](https://github.com/the-benchmarker/web-frameworks/blob/master/SCENARIO.md):

| | Dynamic routing | JSON serialization | JSON deserialization |
| :-- | --: | --: | --: |
| hyper (Rust) | 166,857 | 39,516 | 9,707 |
| net/http (Go) | 80,847 | 20,261 | 3,082 |
| node:http (Node.js) | 64,368 | 34,113 | 13,210 |
| uvicorn (Python) | 48,371 | 18,316 | 6,720 |
| **ezhttp (Bend)** | **14,572** | **5,072** | **1,741** |

<!-- /benchmark -->
