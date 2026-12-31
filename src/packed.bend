# ezhttp/src/packed: a response read off its packed octets (bend-kit-bytes),
# so its body is never turned into text. Only the heads and the chunk-size
# lines are read as text, a few octets each; every decision is
# src/http.bend's, the same one its text parse makes
# (laws/HeadPlannedBeforeBody.bend): which head is final and what its plan
# is (head.final), its reason phrase (phrase.line), and what each chunk-size
# line says (chunk.size). This module only finds those lines and copies the
# body's octets out (trusted below).
#
# `packed.reply.within` reads as `packed.reply` does, and in the JavaScript
# build (`limit.narrow`) tears a head of more than 8192 octets before its blank
# line: that build walks a head with calls that use up its stack.
#
# Trusted, not proved: `packed.reply` reads a response off its packed octets
# as `Http.parse.to` reads the same octets as text
# (laws/InterimResponsesSkipped.bend), acting on src/http.bend's decisions
# in order. From offset 0 it finds each head's end, the first CRLF CRLF at
# or after it (`Bytes.find.from`), at most as many heads as there are
# octets, and reads that head's lines as text; none is torn with `the
# response head has no blank line after it`. It skips the head when
# `interim.skip.of` says so of its status and whether any octet follows its
# blank line, and reads on from there; otherwise its plan is `head.final` of
# the method and its lines, and its reason phrase `phrase.line` of its first
# line (laws/ReasonPhraseFromFinalHead.bend,
# laws/HeadPlannedBeforeBody.bend). An `Unplanned` head is torn with its
# reason. A `Planned` one has its status and fields, and a body by its
# framing: no octets when `Bare`; under `Sized{n}`, torn with `the response
# body stopped before its Content-Length` when fewer than `n` octets follow
# the head, else exactly the first `n` of them
# (laws/ContentLengthFramesBody.bend); every octet after the head when
# `Closed`; when `Chunked`, the chunks from the head's end, at most as many
# as there are octets after it (else `the chunked body is truncated`): with
# no CRLF left to end a chunk-size line it is torn with `chunk.short()`, as
# its last chunk never came (laws/ChunkedBodyNeedsLastChunk.bend); otherwise
# `chunk.size` of the line before its CRLF is acted on: `SizeBad` is torn
# with its reason, `SizeLast` ends the body, and `SizeData{n}` is torn with
# `chunk.short()` unless `n` octets and then CR LF follow the line's CRLF,
# and is otherwise exactly those `n` octets, the body going on at the
# chunk-size line after their CRLF (laws/ChunkDataUnchanged.bend). The body
# is the chunks' octets in order (`packed.join`). It finds lines and copies
# octets out of packed `Array<U32>` words with bend-kit-bytes (trusted in
# src/wire.bend), which no law reaches. Every decision it acts on is
# src/http.bend's and is proved to be the text parse's: which head is final,
# its plan, its reason phrase and each chunk-size line's step. Over a corpus
# of responses (sized, short, to the close, chunked with extensions,
# trailers, short and non-hex chunks, TE with CL, disagreeing CLs, interim
# heads, 204, 304, no blank line, no status line) read by `GET` and `HEAD`,
# it answers exactly what `Http.parse.to` answers (bench/parse.bend).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./http.bend as Http
import ./keep.bend as Keep

# a response read off its octets: torn, or its status, its header fields and
# reason phrase as octet text, whether its connection may be kept (`keep`,
# keep.bend keep.reply), and its body's octets
type Got is Type:
  Torn{why: String}
  Got{status: U32, headers: List<&2, Http.Header>, reason: String, keep: Bool,
    body: Bytes.Bytes}

# a chunked body's octets so far, newest first, or why it was torn
type Parts is Type:  # noqa: L001 holds packed Bytes, which no law reaches (trusted above)
  Bad{why: String}
  Parts{parts: List<&1, Bytes.Bytes>}

# a slice's copy as text, the buffer kept
def packed.text.of(r: Bytes.Bytes & Bytes.Bytes) -> Bytes.Bytes & String:
  (b, piece) = r
  (b, Bytes.to_string(piece))

# n octets from `at` as text (a head or a chunk-size line), the buffer kept
def packed.text(b: Bytes.Bytes, +at: U32, +n: U32) -> Bytes.Bytes & String:
  packed.text.of(Bytes.slice(b, at, n))

# n octets from `at`, the buffer dropped
def packed.copy(b: Bytes.Bytes, +at: U32, +n: U32) -> Bytes.Bytes:
  Bytes.snd(Bytes.slice(b, at, n))

# --- a chunked body (RFC 9112 §7.1), as chunk.size decides ---

# a chunk's octets copied out, then on to the chunk-size line after its CRLF
def packed.chunk.take(
  r: Bytes.Bytes & Bytes.Bytes,
  +next: U32,
  acc: List<&1, Bytes.Bytes>,
  go: Bytes.Bytes -> U32 -> List<&1, Bytes.Bytes> -> Parts
) -> Parts:
  (b, part) = r
  go(b)(next)(part <> acc)

# a chunk of k octets from d, ready when its CRLF follows them
def packed.chunk.ready.is(
  b: Bytes.Bytes,
  +d: U32,
  +k: U32,
  acc: List<&1, Bytes.Bytes>,
  ready: Bool,
  go: Bytes.Bytes -> U32 -> List<&1, Bytes.Bytes> -> Parts
) -> Parts:
  match ready:
    case False{}:
      Bad{Http.chunk.short()}
    case True{}:
      packed.chunk.take(Bytes.slice(b, d, k), (d + k + 2 : U32), acc, go)

# a chunk of k octets from d whose CRLF has been looked for (chunks.ready)
def packed.chunk.ready(
  r: Bytes.Bytes & String,
  +d: U32,
  +k: U32,
  acc: List<&1, Bytes.Bytes>,
  go: Bytes.Bytes -> U32 -> List<&1, Bytes.Bytes> -> Parts
) -> Parts:
  (b, crlf) = r
  packed.chunk.ready.is(b, d, k, acc, String.eq(crlf, "\r\n"), go)

# a chunk of n octets from d: its octets must all be there, and a CRLF after
# them
def packed.chunk.data(
  b: Bytes.Bytes,
  +d: U32,
  +n: Nat,
  acc: List<&1, Bytes.Bytes>,
  fits: Bool,
  go: Bytes.Bytes -> U32 -> List<&1, Bytes.Bytes> -> Parts
) -> Parts:
  match fits:
    case False{}:
      Bad{Http.chunk.short()}
    case True{}:
      +k = U32.from_nat(n)
      packed.chunk.ready(packed.text(b, (d + k : U32), 2), d, k, acc, go)

# what a chunk-size line says, acted on with the octets after it
def packed.chunk.size(
  b: Bytes.Bytes,
  +d: U32,
  +len: U32,
  acc: List<&1, Bytes.Bytes>,
  z: Http.Size,
  go: Bytes.Bytes -> U32 -> List<&1, Bytes.Bytes> -> Parts
) -> Parts:
  match z:
    case Http.SizeBad{why}:
      Bad{why}
    case Http.SizeLast{}:
      Parts{acc}
    case Http.SizeData{+n}:
      packed.chunk.data(b, d, n, acc,
        Nat.is_ge(U32.to_nat((len - d : U32)), Nat.add(n, 2n)), go)

# a chunk-size line read, its octets after its CRLF
def packed.chunk.line(
  r: Bytes.Bytes & String,
  +d: U32,
  +len: U32,
  acc: List<&1, Bytes.Bytes>,
  go: Bytes.Bytes -> U32 -> List<&1, Bytes.Bytes> -> Parts
) -> Parts:
  (b, line) = r
  packed.chunk.size(b, d, len, acc, Http.chunk.size(line), go)

# a chunk-size line that ends at i, or none ends: the body was cut short
def packed.chunk.at(
  r: Bytes.Bytes & Maybe<&2, U32>,
  +p: U32,
  +len: U32,
  acc: List<&1, Bytes.Bytes>,
  go: Bytes.Bytes -> U32 -> List<&1, Bytes.Bytes> -> Parts
) -> Parts:
  (b, at) = r
  match at:
    case None{}:
      Bad{Http.chunk.short()}
    case Some{+i}:
      packed.chunk.line(packed.text(b, p, (i - p : U32)), (i + 2 : U32),
        len, acc, go)

# the chunks from the chunk-size line at p, at most `fuel` of them
def packed.chunks(
  fuel: Nat,
  b: Bytes.Bytes,
  +p: U32,
  +len: U32,
  acc: List<&1, Bytes.Bytes>
) -> Parts:
  match fuel:
    case 0n:
      Bad{"the chunked body is truncated"}
    case 1n+f:
      packed.chunk.at(Bytes.find.from(b, "\r\n", p), p, len, acc,
        b2 => q => a2 => packed.chunks(f, b2, q, len, a2))

# the pieces in order, each appended to what came before it, in a loop:
# `Bytes.concat` holds a call for every piece
def packed.join(
  parts: List<&1, Bytes.Bytes>,
  so_far: Bytes.Bytes
) -> Bytes.Bytes:
  match parts:
    case Nil{}:
      so_far
    case Con{b, t}:
      packed.join(t, Bytes.append(so_far, b))

# a chunked body's octets in order, or why it was torn
def packed.chunked(
  st: U32,
  hs: List<&2, Http.Header>,
  reason: String,
  keep: Bool,
  r: Parts
) -> Got:
  match r:
    case Bad{why}:
      Torn{why}
    case Parts{ps}:
      Got{st, hs, reason, keep,
        packed.join(List.reverse(&1, Bytes.Bytes, ps), Bytes.new(0))}

# --- the body under its framing (RFC 9112 §6.3) ---

# a body framed by Content-Length: torn when fewer octets arrived
def packed.sized(
  st: U32,
  hs: List<&2, Http.Header>,
  reason: String,
  keep: Bool,
  b: Bytes.Bytes,
  +q: U32,
  +n: Nat,
  short: Bool
) -> Got:
  match short:
    case True{}:
      Torn{"the response body stopped before its Content-Length"}
    case False{}:
      Got{st, hs, reason, keep, packed.copy(b, q, U32.from_nat(n))}

# the octets after the final head, as its framing says
def packed.body(
  st: U32,
  hs: List<&2, Http.Header>,
  reason: String,
  keep: Bool,
  f: Http.Frame,
  b: Bytes.Bytes,
  +q: U32,
  +len: U32
) -> Got:
  match f:
    case Http.Bare{}:
      Got{st, hs, reason, keep, Bytes.new(0)}
    case Http.Sized{+n}:
      packed.sized(st, hs, reason, keep, b, q, n,
        Nat.is_lt(U32.to_nat((len - q : U32)), n))
    case Http.Chunked{}:
      packed.chunked(st, hs, reason, keep,
        packed.chunks(U32.to_nat((len - q : U32)), b, q, len, []))
    case Http.Closed{}:
      Got{st, hs, reason, keep, packed.copy(b, q, (len - q : U32))}

# the final head's plan carried out on the octets after it
def packed.final(
  p: Http.Plan,
  reason: String,
  keep: Bool,
  b: Bytes.Bytes,
  +q: U32,
  +len: U32
) -> Got:
  match p:
    case Http.Unplanned{why}:
      Torn{why}
    case Http.Planned{st, hs, f}:
      packed.body(st, hs, reason, keep, f, b, q, len)

# --- the heads (RFC 9112 §2.1, RFC 9110 §15.2) ---

# an interim head is skipped, any other is the final one
def packed.step(
  +asked: Bool,
  b: Bytes.Bytes,
  +q: U32,
  +len: U32,
  +ls: List<&2, String>,
  skip: Bool,
  rest: Bytes.Bytes -> U32 -> Got
) -> Got:
  match skip:
    case True{}:
      rest(b)(q)
    case False{}:
      packed.final(Http.head.final(asked, ls), Http.phrase.line(Http.first(ls)),
        Keep.keep.reply(asked, ls, U32.to_nat((len - q : U32))), b, q, len)

# a head read as text, and the octets after its blank line from q
def packed.head.text(
  +asked: Bool,
  r: Bytes.Bytes & String,
  +q: U32,
  +len: U32,
  rest: Bytes.Bytes -> U32 -> Got
) -> Got:
  (b, before) = r
  +ls = Http.head.lines(before)
  packed.step(asked, b, q, len, ls,
    Http.interim.skip.of(Http.status.of(ls), U32.is_lt(q, len)), rest)

# why a head over what a JavaScript build takes is torn
def packed.over() -> String:
  "the response head is over 8192 octets, more than a JavaScript build takes"

# a head that has no blank line: too long already, or cut off
def packed.unended(big: Bool) -> Got:
  match big:
    case True{}:
      Torn{packed.over()}
    case False{}:
      Torn{"the response head has no blank line after it"}

# a head of `i - p` octets before its blank line, unless that is over what
# this build takes
def packed.head.sized(
  +asked: Bool,
  b: Bytes.Bytes,
  +p: U32,
  +i: U32,
  +len: U32,
  big: Bool,
  rest: Bytes.Bytes -> U32 -> Got
) -> Got:
  match big:
    case True{}:
      Torn{packed.over()}
    case False{}:
      packed.head.text(asked, packed.text(b, p, (i - p : U32)), (i + 4 : U32),
        len, rest)

# a head that ends at i, or none ends
def packed.head(
  +asked: Bool,
  r: Bytes.Bytes & Maybe<&2, U32>,
  +p: U32,
  +len: U32,
  +most: U32,
  rest: Bytes.Bytes -> U32 -> Got
) -> Got:
  (b, at) = r
  match at:
    case None{}:
      packed.unended(U32.is_lt(most, (len - p : U32)))
    case Some{+i}:
      packed.head.sized(asked, b, p, i, len, U32.is_lt(most, (i - p : U32)),
        rest)

# the heads in turn from p, at most `fuel` of them
def packed.heads(
  fuel: Nat,
  +asked: Bool,
  b: Bytes.Bytes,
  +p: U32,
  +len: U32,
  +most: U32
) -> Got:
  match fuel:
    case 0n:
      Torn{"the response head has no blank line after it"}
    case 1n+f:
      packed.head(asked, Bytes.find.from(b, "\r\n\r\n", p), p, len, most,
        b2 => q => packed.heads(f, asked, b2, q, len, most))

# --- whether the head being received is over 8192 octets ---

# after a head that is not over: the next one, when this was an interim one
def packed.long.next(
  b: Bytes.Bytes,
  interim: Bool,
  +q: U32,
  rest: Bytes.Bytes -> U32 -> Bytes.Bytes & Bool
) -> Bytes.Bytes & Bool:
  match interim:
    case True{}:
      rest(b)(q)
    case False{}:
      (b, False{})

# the head at `p` ended `i - p` octets on: over, or one of status 1xx, after
# which the next head is looked at, or the last there is to look at
def packed.long.head(
  r: Bytes.Bytes & String,
  +i: U32,
  big: Bool,
  rest: Bytes.Bytes -> U32 -> Bytes.Bytes & Bool
) -> Bytes.Bytes & Bool:
  (b, first) = r
  match big:
    case True{}:
      (b, True{})
    case False{}:
      packed.long.next(b, String.eq(first, "1"), (i + 4 : U32), rest)

def packed.long.at(
  r: Bytes.Bytes & Maybe<&2, U32>,
  +p: U32,
  +len: U32,
  rest: Bytes.Bytes -> U32 -> Bytes.Bytes & Bool
) -> Bytes.Bytes & Bool:
  (b, at) = r
  match at:
    case None{}:
      (b, U32.is_lt(8195, (len - p : U32)))
    case Some{+i}:
      packed.long.head(packed.text(b, (p + 9 : U32), 1), i,
        U32.is_lt(8192, (i - p : U32)), rest)

def packed.long.go(
  fuel: Nat,
  b: Bytes.Bytes,
  +p: U32,
  +len: U32
) -> Bytes.Bytes & Bool:
  match fuel:
    case 0n:
      (b, False{})
    case 1n+f:
      packed.long.at(Bytes.find.from(b, "\r\n\r\n", p), p, len,
        b2 => q => packed.long.go(f, b2, q, len))

def packed.long.of(r: Bytes.Bytes & U32) -> Bytes.Bytes & Bool:
  (b, +len) = r
  packed.long.go(U32.to_nat(len), b, 0, len)

# whether a head of the octets received so far is over 8192 octets, ended or
# not, and the octets back
def packed.long(b: Bytes.Bytes) -> Bytes.Bytes & Bool:
  packed.long.of(Bytes.length(b))

# the response to a request with this method, its octets counted
def packed.reply.of(+method: String, r: Bytes.Bytes & U32, +most: U32) -> Got:
  (b, +len) = r
  packed.heads(U32.to_nat(len), String.eq(method, "HEAD"), b, 0, len, most)

def packed.most.of(wide: Bool) -> U32:
  match wide:
    case True{}:
      4294967295
    case False{}:
      8192

# the longest head a build takes, `narrow` as `limit.narrow` gives it: any in
# the C build, 8192 octets in the JavaScript build
def packed.most(narrow: U32) -> U32:
  packed.most.of(U32.is_eq(narrow, 0))

# a response read off its octets, its heads held to what this build takes
def packed.reply.within(+method: String, b: Bytes.Bytes, narrow: U32) -> Got:
  packed.reply.of(method, Bytes.length(b), packed.most(narrow))

# the response to a request with this method, read off its octets as
# parse.to reads its text (laws/InterimResponsesSkipped.bend,
# laws/HeadPlannedBeforeBody.bend, trusted above)
def packed.reply(+method: String, b: Bytes.Bytes) -> Got:
  packed.reply.within(method, b, 0)
