# proofs of laws/StreamedRepliesAreChunked.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/held.bend as Held
import ../laws/StreamedRepliesAreChunked.bend as Laws

def Laws.stream_head(status, e, hs):
  %e : {"HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
    ++ "Connection: close\r\n" ++ Http.headers.lines(Http.headers.flat(hs))
    ++ Http.te.line(Bool.not(_)) ++ "\r\n"
    == "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ "Connection: close\r\n" ++ Http.headers.lines(Http.headers.flat(hs))
      ++ "Transfer-Encoding: chunked\r\n" ++ "\r\n" : String}
  {==}

def Laws.stream_head_bare(status, e, hs):
  %e : {"HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
    ++ "Connection: close\r\n" ++ Http.headers.lines(Http.headers.flat(hs))
    ++ Http.te.line(Bool.not(_)) ++ "\r\n"
    == "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ "Connection: close\r\n" ++ Http.headers.lines(Http.headers.flat(hs)) ++ ""
      ++ "\r\n" : String}
  {==}

def Laws.chunk_line(_n):
  {==}

def Laws.hex_at(_n, _k):
  {==}

def Laws.hex_nib(_v):
  {==}

def Laws.chunk_empty(n, e):
  %e : {Http.chunk.frame.of(n, _) == Http.NoChunk{} : Http.Chunk}
  {==}

def Laws.chunk_some(n, e):
  %e : {Http.chunk.frame.of(n, _) == Http.Chunk{Http.chunk.line(n)} : Http.Chunk}
  {==}

def Laws.chunk_end(_s, e):
  %e : {Http.chunk.end() ++ _ == "0\r\n\r\n" : String}
  {==}

def Laws.new_client(_on, _status, _hs, _n):
  ({==}, ({==}, ({==}, {==})))

def Laws.old_head(_on, _status, _hs):
  {==}

def Laws.old_body(n, e):
  %e : {Step.step.chunk.plain(_) == Http.Chunk{""} : Http.Chunk}
    & {Step.step.chunk.after(True{}) == "" : String}
    & {Step.step.chunk.last(True{}) == None{} : Maybe<&2, String>}
  ({==}, ({==}, {==}))

def Laws.old_empty(n, e):
  %e : {Step.step.chunk.plain(_) == Http.NoChunk{} : Http.Chunk}
  {==}

def Laws.client_method(_method, _old):
  {==}

def Laws.old_line(_start, _fields):
  {==}

def Laws.old_text(raw, line, rest, e):
  %e : {Step.step.old.cut(_) == Step.step.old([line]) : Bool}
  {==}

# the version is kept whether the request is bad or not
law old_whole:
  for req: Http.Request
  for -body: Bytes.Bytes
  for +old: Bool
  for +before: String
  for +ls: List<&2, String>
  for +left: String
  {Held.held.old(Held.held.whole.of(req, body, old, before, ls, left)) == old
    : Bool}

def old_whole(req, body, old, before, ls, left):
  match req:
    case Http.Bad{_}:
      {==}
    case Http.Request{_, _, _, _}:
      {==}

def Laws.old_held(before, ls, _at, _size, body, left):
  old_whole(Held.held.head(ls), body, Step.step.old(ls), before, ls, left)
