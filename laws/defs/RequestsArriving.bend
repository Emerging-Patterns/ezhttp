# how a request that is still arriving reads
import Base
import ../../src/http.bend as Http
import ./ChunksReachLast.bend as Last

# whether a request did not parse
def bad(r: Http.Request) -> Bool:
  match r:
    case Http.Bad{why}:
      True{}
    case Http.Request{method, target, headers, body}:
      False{}

# whether a body's chunks have reached the last one, but not the end of the
# trailer section after it
def trailing.body(+body: String) -> Bool:
  Bool.and(Last.whole(body), Bool.not(Http.chunks.ended(String.length(body),
    Http.divide(body, "\r\n"))))

# the same for what comes after a head, if the head has ended
def trailing.of(c: Http.Cut) -> Bool:
  match c:
    case Http.NoCut{}:
      False{}
    case Http.Cut{before, after}:
      trailing.body(after)

# whether a request's chunks have all arrived and its trailer section has not
def trailing(raw: String) -> Bool:
  trailing.of(Http.divide(raw, "\r\n\r\n"))
