# For every client that isn't HTTP/1.0, every status and header fields, the
# head of a streamed reply after which the connection ends (`respond.stream`; one after which it goes on differs in
# its Connection line, laws/ReplyEndsWhereItSays.bend) is the status line, `Connection: close` CRLF and the
# header lines, then `Transfer-Encoding: chunked` CRLF unless the status is
# 204 or 304 (RFC 9112 §6.1), then CRLF; each chunk of `n` octets is written
# (`chunk.frame`) as its size in 8 lowercase hexadecimal digits
# (`chunk.line`) and CRLF, its octets, and CRLF, and a chunk of 0 octets
# writes nothing, since it would end the body; the body ends with `0` CRLF
# CRLF (RFC 9112 §7.1).
#
# An HTTP/1.0 client knows no chunks, so it is sent none, nor any
# Transfer-Encoding (RFC 9112 §6.1): the head is the same without that line,
# each chunk's octets follow as they are, and closing the connection ends the
# body (laws/ReplyEndsWhereItSays.bend closes it). Which client it is, is the
# version of the request's first line.
#
# also rests on: laws/ReplyFieldsKeepTheirLine.bend (how a header line is
# written)
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/held.bend as Held

# LAW (RFC 9112 §7.1): a streamed reply with a body is chunked
law stream_head:
  for +status: U32
  for e: {False{} == Http.status.nocontent(status) : Bool}
  for hs: List<&2, Http.Header>
  {Http.respond.stream(status, hs)
    == "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ "Connection: close\r\n" ++ Http.headers.lines(Http.headers.flat(hs))
      ++ "Transfer-Encoding: chunked\r\n" ++ "\r\n" : String}

# LAW (RFC 9112 §6.1): a streamed 204 or 304 sends no Transfer-Encoding
law stream_head_bare:
  for +status: U32
  for e: {True{} == Http.status.nocontent(status) : Bool}
  for hs: List<&2, Http.Header>
  {Http.respond.stream(status, hs)
    == "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ "Connection: close\r\n" ++ Http.headers.lines(Http.headers.flat(hs)) ++ ""
      ++ "\r\n" : String}

# LAW: a chunk's size line is its 8 hex digits, high first, then CRLF
law chunk_line:
  for +n: U32
  {Http.chunk.line(n)
    == SCon{Http.hex.at(n, 28n), SCon{Http.hex.at(n, 24n),
      SCon{Http.hex.at(n, 20n), SCon{Http.hex.at(n, 16n),
      SCon{Http.hex.at(n, 12n), SCon{Http.hex.at(n, 8n),
      SCon{Http.hex.at(n, 4n), SCon{Http.hex.at(n, 0n), "\r\n"}}}}}}}}
    : String}

# LAW: a hex digit is the 4 bits at its shift, 0-9 then lowercase a-f
law hex_at:
  for +n: U32
  for k: Nat
  {Http.hex.at(n, k) == Http.hex.nib(U32.and(U32.shrn(n, k), 15)) : Char}

# LAW: a value below 10 is its decimal digit, any other `a` onwards
law hex_nib:
  for +v: U32
  {Http.hex.nib(v) == Char.from_u32(Bool.pick(U32, U32.is_lt(v, 10),
    U32.add(v, 48), U32.add(v, 87))) : Char}

# LAW: an empty chunk is not written
law chunk_empty:
  for +n: U32
  for e: {True{} == U32.is_eq(n, 0) : Bool}
  {Http.chunk.frame(n) == Http.NoChunk{} : Http.Chunk}

# LAW: any other chunk is written after its size line
law chunk_some:
  for +n: U32
  for e: {False{} == U32.is_eq(n, 0) : Bool}
  {Http.chunk.frame(n) == Http.Chunk{Http.chunk.line(n)} : Http.Chunk}

# LAW (RFC 9112 §7.1): the body ends with the last chunk and no trailer
law chunk_end:
  for s: String
  for e: {"" == s : String}
  {Http.chunk.end() ++ s == "0\r\n\r\n" : String}

# --- what each client is sent ---

# LAW: a client that isn't HTTP/1.0 is sent the head above, or the one of a
# connection that goes on, and chunks as above
law new_client:
  for +on: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +n: U32
  {Step.step.stream.head(False{}, on, status, hs)
    == Http.respond.stream.with(on, status, hs) : String}
  & {Step.step.chunk.frame(False{}, n) == Http.chunk.frame(n) : Http.Chunk}
  & {Step.step.chunk.after(False{}) == "\r\n" : String}
  & {Step.step.chunk.last(False{}) == Some{Http.chunk.end()}
    : Maybe<&2, String>}

# LAW (RFC 9112 §6.1): an HTTP/1.0 client's head has no Transfer-Encoding
law old_head:
  for +on: Bool
  for +status: U32
  for hs: List<&2, Http.Header>
  {Step.step.stream.head(True{}, on, status, hs)
    == "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ Http.conn.line(on) ++ Http.headers.lines(Http.headers.flat(hs))
      ++ "\r\n" : String}

# LAW: nothing is written around its octets, nor after the last
law old_body:
  for +n: U32
  for e: {False{} == U32.is_eq(n, 0) : Bool}
  {Step.step.chunk.frame(True{}, n) == Http.Chunk{""} : Http.Chunk}
  & {Step.step.chunk.after(True{}) == "" : String}
  & {Step.step.chunk.last(True{}) == None{} : Maybe<&2, String>}

# LAW: and an empty chunk is not written to it either
law old_empty:
  for +n: U32
  for e: {True{} == U32.is_eq(n, 0) : Bool}
  {Step.step.chunk.frame(True{}, n) == Http.NoChunk{} : Http.Chunk}

# --- which client it is ---

# LAW: what the reply is shaped by keeps the request's method
law client_method:
  for +method: String
  for +old: Bool
  {Step.step.client.method(Step.Client{method, old}) == method : String}

# LAW: it is an HTTP/1.0 one exactly when its request's first line says so
law old_line:
  for +start: String
  for +fields: List<&2, String>
  {Step.step.old(start <> fields)
    == String.eq(Http.version.of(start), "HTTP/1.0") : Bool}

# LAW: a request read as text is judged by its first line, a blank line before
# it passed over (laws/BlankLineBeforeRequest.bend)
law old_text:
  for +raw: String
  for +line: String
  for +rest: String
  for e: {Http.Cut{line, rest} == Http.divide(Http.head.open(raw), "\r\n")
    : Http.Cut}
  {Step.step.old.text(raw) == Step.step.old([line]) : Bool}

# LAW: and so is one whose body stays in its octets
law old_held:
  for +before: String
  for +ls: List<&2, String>
  for +at: U32
  for +size: Nat
  for body: Bytes.Bytes
  for +left: String
  {Held.held.old(Held.held.whole(Held.Want{before, ls, at, size}, body, left))
    == Step.step.old(ls) : Bool}
