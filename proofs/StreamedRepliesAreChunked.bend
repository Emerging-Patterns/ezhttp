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

def Laws.old_held(_before, _ls, _at, _size, _body, _left):
  {==}
