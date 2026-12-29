# proofs of laws/ChunkedBodyNeedsLastChunk.bend
import Base
import ../src/http.bend as Http
import ../laws/ChunkedBodyNeedsLastChunk.bend as Laws
import ../laws/HeadPlannedBeforeBody.bend as Head
import ../laws/defs/ChunksReachLast.bend as Last
import ./HeadPlannedBeforeBody.bend as PHead
import ./lemmas/BaseEqualities.bend as M

# whether a scan found nothing wrong
def none(m: Maybe<&2, String>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{why}:
      False{}

law scan_ready:
  for +n: Nat
  for +text: String
  for ready: Bool
  for +f: Nat
  for ih: @c: Http.Cut -> {none(Http.chunks.scan(f, c)) == Last.reach(f, c)
    : Bool}
  {none(Http.chunks.scan.step(Http.chunk.next.data(text, n, ready),
    cut => Http.chunks.scan(f, cut)))
    == Last.after(ready, Http.divide(Http.octs.drop(text, Nat.add(n, 2n)),
      "\r\n"), cut => Last.reach(f, cut)) : Bool}

def scan_ready(n, text, ready, f, ih):
  match ready:
    case False{}:
      {==}
    case True{}:
      ih(Http.divide(Http.octs.drop(text, Nat.add(n, 2n)), "\r\n"))

law scan_line:
  for z: Http.Size
  for +text: String
  for +f: Nat
  for ih: @c: Http.Cut -> {none(Http.chunks.scan(f, c)) == Last.reach(f, c)
    : Bool}
  {none(Http.chunks.scan.step(Http.chunk.next(z, text),
    cut => Http.chunks.scan(f, cut)))
    == Last.line(z, text, cut => Last.reach(f, cut)) : Bool}

def scan_line(z, text, f, ih):
  match z:
    case Http.SizeBad{why}:
      {==}
    case Http.SizeLast{}:
      {==}
    case Http.SizeData{+n}:
      scan_ready(n, text, Http.chunks.ready(text, n), f, ih)

# a scan finds nothing wrong exactly when the chunks reach the last one
law scan_reach:
  for fuel: Nat
  for c: Http.Cut
  {none(Http.chunks.scan(fuel, c)) == Last.reach(fuel, c) : Bool}

def scan_reach(fuel, c):
  match fuel c:
    case 0n _:
      {==}
    case 1n+f Http.NoCut{}:
      {==}
    case 1n+g Http.Cut{+before, +text}:
      +f = g
      Equal.trans(Bool,
        none(Http.chunks.scan.step(Http.chunks.next(before, text),
          cut => Http.chunks.scan(f, cut))),
        none(Http.chunks.scan.step(Http.chunk.next(Http.chunk.size(before),
          text), cut => Http.chunks.scan(f, cut))),
        Last.line(Http.chunk.size(before), text, cut => Last.reach(f, cut)),
        Equal.cong(Http.Next, Bool,
          x => none(Http.chunks.scan.step(x, cut => Http.chunks.scan(f, cut))),
          Http.chunks.next(before, text),
          Http.chunk.next(Http.chunk.size(before), text),
          Head.size_next(before, text)),
        scan_line(Http.chunk.size(before), text, f, cut => scan_reach(f, cut)))

# what a scan found, for a body whose chunks reach the last one or not
law scan_is:
  for +body: String
  for +b: Bool
  for e: {b == Last.whole(body) : Bool}
  {none(Http.chunks.scan(String.length(body), Http.divide(body, "\r\n")))
    == b : Bool}

def scan_is(body, b, e):
  Equal.trans(Bool,
    none(Http.chunks.scan(String.length(body), Http.divide(body, "\r\n"))),
    Last.whole(body), b,
    scan_reach(String.length(body), Http.divide(body, "\r\n")),
    Equal.sym(Bool, b, Last.whole(body), e))

law reply_whole:
  for st: U32
  for hs: List<&2, Http.Header>
  for +body: String
  for m: Maybe<&2, String>
  for e: {none(m) == True{} : Bool}
  {Http.parse.chunked(st, hs, body, m)
    == Http.Reply{st, hs, Http.dechunk(body)} : Http.Reply}

def reply_whole(st, hs, body, m, e):
  match m:
    case None{}:
      {==}
    case Some{why}:
      M.eq.bit.absurd(&2, {Http.Torn{why}
        == Http.Reply{st, hs, Http.dechunk(body)} : Http.Reply}, e)

def Laws.response_whole(st, hs, body, e):
  reply_whole(st, hs, body,
    Http.chunks.scan(String.length(body), Http.divide(body, "\r\n")),
    scan_is(body, True{}, e))

law reply_cut:
  for st: U32
  for hs: List<&2, Http.Header>
  for +body: String
  for m: Maybe<&2, String>
  for e: {none(m) == False{} : Bool}
  exs why: String
  {Http.parse.chunked(st, hs, body, m) == Http.Torn{why} : Http.Reply}

def reply_cut(st, hs, body, m, e):
  match m:
    case Some{why}:
      (why, {==})
    case None{}:
      ("", M.eq.bit.absurd(&2, {Http.Reply{st, hs, Http.dechunk(body)}
        == Http.Torn{""} : Http.Reply}, Equal.sym(Bool, True{}, False{}, e)))

def Laws.response_cut(st, hs, body, e):
  reply_cut(st, hs, body,
    Http.chunks.scan(String.length(body), Http.divide(body, "\r\n")),
    scan_is(body, False{}, e))

law ask_whole:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for +body: String
  for m: Maybe<&2, String>
  for e: {none(m) == True{} : Bool}
  {Http.ask.chunked(method, target, hs, body, m)
    == Http.Request{method, target, hs, Http.dechunk(body)} : Http.Request}

def ask_whole(method, target, hs, body, m, e):
  match m:
    case None{}:
      {==}
    case Some{why}:
      M.eq.bit.absurd(&2, {Http.Bad{why}
        == Http.Request{method, target, hs, Http.dechunk(body)}
        : Http.Request}, e)

def Laws.request_whole(method, target, hs, body, e):
  ask_whole(method, target, hs, body,
    Http.chunks.scan(String.length(body), Http.divide(body, "\r\n")),
    scan_is(body, True{}, e))

law ask_cut:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for +body: String
  for m: Maybe<&2, String>
  for e: {none(m) == False{} : Bool}
  exs why: String
  {Http.ask.chunked(method, target, hs, body, m) == Http.Bad{why}
    : Http.Request}

def ask_cut(method, target, hs, body, m, e):
  match m:
    case Some{why}:
      (why, {==})
    case None{}:
      ("", M.eq.bit.absurd(&2,
        {Http.Request{method, target, hs, Http.dechunk(body)} == Http.Bad{""}
        : Http.Request}, Equal.sym(Bool, True{}, False{}, e)))

def Laws.request_cut(method, target, hs, body, e):
  ask_cut(method, target, hs, body,
    Http.chunks.scan(String.length(body), Http.divide(body, "\r\n")),
    scan_is(body, False{}, e))
