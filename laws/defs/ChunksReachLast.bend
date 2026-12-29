# whether a chunked body's chunks reach its last one
import Base
import ../../src/http.bend as Http

# after a chunk: on to the next chunk-size line when its octets and their
# CRLF are there
def after(ready: Bool, cut: Http.Cut, rest: Http.Cut -> Bool) -> Bool:
  match ready:
    case False{}:
      False{}
    case True{}:
      rest(cut)

# what a chunk-size line says: a size 0 is the last chunk
def line(z: Http.Size, +text: String, rest: Http.Cut -> Bool) -> Bool:
  match z:
    case Http.SizeBad{why}:
      False{}
    case Http.SizeLast{}:
      True{}
    case Http.SizeData{+n}:
      after(Http.chunks.ready(text, n),
        Http.divide(Http.octs.drop(text, Nat.add(n, 2n)), "\r\n"), rest)

# whether every chunk from this chunk-size line on is whole until one of
# size 0, within `fuel` chunks
def reach(fuel: Nat, c: Http.Cut) -> Bool:
  match fuel c:
    case 0n _:
      False{}
    case 1n+f Http.NoCut{}:
      False{}
    case 1n+f Http.Cut{before, text}:
      line(Http.chunk.size(before), text, cut => reach(f, cut))

# whether a whole chunked body does, from its first chunk-size line
def whole(+body: String) -> Bool:
  reach(String.length(body), Http.divide(body, "\r\n"))
