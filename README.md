![ezhttp](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/ezhttp.png)

# ezhttp

HTTP/1.1 client and server for [Bend 2](https://github.com/bendlang/bend), with TLS, connection pooling, multipart forms, cookies, caching, and CORS.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

HTTPS requires OpenSSL 3 at runtime.

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import ezhttp@0.55.0.0/main.bend as Http
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/ezhttp@0.55.0.0>.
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
import ezhttp@0.55.0.0/main.bend as Http
import ezhttp@0.55.0.0/src/client.bend as Client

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
import ezhttp@0.55.0.0/main.bend as Http
import ezhttp@0.55.0.0/src/http.bend as Msg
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

Requests per second on one core of GitHub's runner (AMD EPYC 9V74), for the JSON routes of [web-frameworks](https://github.com/the-benchmarker/web-frameworks/blob/master/SCENARIO.md):

| | Dynamic routing | JSON serialization | JSON deserialization |
| :-- | --: | --: | --: |
| hyper (Rust) | 123,354 | 43,997 | 10,665 |
| net/http (Go) | 68,852 | 20,930 | 2,964 |
| node:http (Node.js) | 54,681 | 31,022 | 11,330 |
| uvicorn (Python) | 42,443 | 18,643 | 7,039 |
| **ezhttp (Bend)** | **17,822** | **5,273** | **1,989** |

<!-- /benchmark -->
