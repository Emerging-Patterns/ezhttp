# ezhttp/src/http: HTTP/1.1 message text for client and server — request and
# response formatting/parsing — with no sockets. Semantics follow RFC 9110;
# message syntax and framing follow RFC 9112. TLS is outside this module.
import Base
import ./safe.bend as Safe
import ./url.bend as Url

# a string divided at the first occurrence of a pattern, or not divided at all
type Cut is Data:
  NoCut{}
  Cut{before: String, after: String}

# one header field name and value (RFC 9110 §5 / RFC 9112 §5)
type Header is Data:
  H{name: String, value: String}

# what a response turned out to be: status, headers, framed body — or why not
type Reply is Data:
  Torn{why: String}
  Reply{status: U32, headers: List<&2, Header>, body: String}

# the first of a list of pieces, "" when there are none
def first(ps: List<&2, String>) -> String:
  match ps:
    case []:
      ""
    case h <> t:
      h

# the characters of `out`, last first, put in front of `tail`
def rev.onto(out: String, tail: String) -> String:
  match out:
    case SNil{}:
      tail
    case SCon{c, r}:
      rev.onto(r, SCon{c, tail})

# the text before the first `sep`, all of it when there is none: the first
# piece of `String.split`, which holds a call for every character
# (proofs/LongWalksAreLoops.bend proves them the same)
def upto.on(
  here: Bool,
  h: Char,
  before: String,
  rest: String -> String
) -> String:
  match here:
    case True{}:
      rev.onto(before, "")
    case False{}:
      rest(SCon{h, before})

# the walk, from where `before` has been passed
def upto.loop(s: String, +sep: Char, before: String) -> String:
  match s:
    case SNil{}:
      rev.onto(before, "")
    case SCon{+h, t}:
      upto.on(Char.is_eq(h, sep), h, before, b => upto.loop(t, sep, b))

# the second of a list of pieces, "" when there is no second
def second(ps: List<&2, String>) -> String:
  match ps:
    case []:
      ""
    case h <> t:
      first(t)

# one char of the divide, put back on the front of what the rest found
def divide.push(h: Char, r: Cut) -> Cut:
  match r:
    case NoCut{}:
      NoCut{}
    case Cut{before, after}:
      Cut{SCon{h, before}, after}

# one step of the walk; rest is a thunk so Bool.pick does not force recursion
def divide.step(
  here: Bool,
  h: Char,
  t: String,
  n: Nat,
  rest: Unit -> Cut
) -> Cut:
  match here:
    case True{}:
      Cut{"", String.drop(SCon{h, t}, n)}
    case False{}:
      divide.push(h, rest(Unit{}))

# the walk: stop at the first hit
def divide.go(s: String, +pat: String, +n: Nat) -> Cut:
  match s:
    case SNil{}:
      NoCut{}
    case SCon{+h, +t}:
      divide.step(String.starts_with(SCon{h, t}, pat), h, t, n,
        _u => divide.go(t, pat, n))

# `divide.go` holds a call for every character before the hit, and a
# JavaScript build runs out of stack some thousands of them in; `divide` is
# the same walk as a loop (proofs/LongWalksAreLoops.bend proves it gives what
# `divide.go` gives), holding the characters passed, the last first
def divide.on(
  here: Bool,
  +h: Char,
  t: String,
  n: Nat,
  before: String,
  rest: String -> Cut
) -> Cut:
  match here:
    case True{}:
      Cut{rev.onto(before, ""), String.drop(SCon{h, t}, n)}
    case False{}:
      rest(SCon{h, before})

# the walk, from where `before` has been passed
def divide.loop(s: String, +pat: String, +n: Nat, before: String) -> Cut:
  match s:
    case SNil{}:
      NoCut{}
    case SCon{+h, +t}:
      divide.on(String.starts_with(SCon{h, t}, pat), h, t, n, before,
        b => divide.loop(t, pat, n, b))

# a string in two halves around the first occurrence of a pattern
def divide(s: String, +pat: String) -> Cut:
  divide.loop(s, pat, String.length(pat), "")

# the value of one hex digit's code point, or 16 when it is not one
def hex.of(+u: U32) -> U32:
  Bool.pick(U32, Bool.and(U32.is_ge(u, 48), U32.is_le(u, 57)), U32.sub(u, 48),
    Bool.pick(U32, Bool.and(U32.is_ge(u, 97), U32.is_le(u, 102)), U32.sub(u, 87),
      Bool.pick(U32, Bool.and(U32.is_ge(u, 65), U32.is_le(u, 70)), U32.sub(u, 55),
        16)))

# the value of one hex digit, or 16 when the char is not one
def hex.val(c: Char) -> U32:
  hex.of(Char.to_u32(c))

# one step of the hex read
def hex.step(done: Bool, acc: Nat, rest: Unit -> Nat) -> Nat:
  match done:
    case True{}:
      acc
    case False{}:
      rest(Unit{})

# the hex digits at the front of a string, read until one is not a digit
def hex.go(s: String, +acc: Nat) -> Nat:
  match s:
    case SNil{}:
      acc
    case SCon{+h, t}:
      +v = hex.val(h)
      hex.step(U32.is_ge(v, 16), acc,
        _u => hex.go(t, Nat.add(Nat.mul(acc, 16n), U32.to_nat(v))))

# chunk-size from a chunk header (RFC 9112 §7.1); extensions after `;` ignored
def hexlen(s: String) -> Nat:
  hex.go(String.trim(upto.loop(s, ';', "")), 0n)

# whether a character is a hex digit
def hex.digit(c: Char) -> Bool:
  U32.is_lt(hex.val(c), 16)

# the rest of a hex token once the first digit is known
def hex.rest(token: String, good: Bool) -> Bool:
  match token good:
    case _ False{}:
      False{}
    case SNil{} True{}:
      True{}
    case SCon{h, t} True{}:
      hex.rest(t, hex.digit(h))

# whether a token is one or more hex digits
def hex.digits(token: String) -> Bool:
  match token:
    case SNil{}:
      False{}
    case SCon{h, t}:
      hex.rest(t, hex.digit(h))

# one character of the leading zeros' strip
def zeros.bare.at(zero: Bool, h: Char, t: String, rest: Unit -> String) -> String:
  match zero:
    case True{}:
      rest(Unit{})
    case False{}:
      SCon{h, t}

# a token without its leading zeros
def zeros.bare(token: String) -> String:
  match token:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      zeros.bare.at(Char.is_eq(h, '0'), h, t, _u => zeros.bare(t))

# the most digits a chunk size may have after its leading zeros: enough for
# 16 TiB, and few enough that no size, nor a sum it goes into, passes 2^48 -
# 1. Bend's runtime ends the process on a Nat past that, so a longer size
# would let one peer stop the whole program (RFC 9112 §7.1 asks a recipient
# to expect such sizes).
def hex.most() -> Nat:
  11n

# a chunk-size token is one or more hex digits (RFC 9112 §7.1), at most
# hex.most() of them after its leading zeros
# (laws/ChunkSizeHasAtMostElevenDigits.bend)
def hex.well(+token: String) -> Bool:
  Bool.and(hex.digits(token),
    Nat.is_le(String.length(zeros.bare(token)), hex.most()))

# the chunk-size token, extensions after `;` removed
def chunks.token(before: String) -> String:
  String.trim(upto.loop(before, ';', ""))

# octets one code point takes in UTF-8, for a text written onto the wire
# (RFC 3629 §3). Content-Length counts octets (RFC 9110 §8.6); a Bend String
# counts code points.
def utf8.width(+u: U32) -> Nat:
  Bool.pick(Nat, U32.is_lt(u, 128), 1n,
    Bool.pick(Nat, U32.is_lt(u, 2048), 2n,
      Bool.pick(Nat, U32.is_lt(u, 65536), 3n, 4n)))

# how many octets of UTF-8 a text is, on top of those counted so far. It
# calls itself last, as every walk over a body does: the interpreter's stack
# ends after some thousands of calls that wait for one another.
def utf8.len.go(s: String, so_far: Nat) -> Nat:
  match s:
    case SNil{}:
      so_far
    case SCon{h, t}:
      utf8.len.go(t, Nat.add(so_far, utf8.width(Char.to_u32(h))))

# how many octets of UTF-8 a text is
def utf8.len(s: String) -> Nat:
  utf8.len.go(s, 0n)

# What is received is octets, one character each
# (laws/OneOctetPerChar.bend): the octs.* walks below count a character as
# one octet.

# octets one received character stands for: one
def octs.width(+_u: U32) -> Nat:
  1n

# how many octets a received text is, on top of those counted so far
def octs.len.go(s: String, so_far: Nat) -> Nat:
  match s:
    case SNil{}:
      so_far
    case SCon{h, t}:
      octs.len.go(t, Nat.add(octs.width(Char.to_u32(h)), so_far))

# how many octets a received text is
def octs.len(s: String) -> Nat:
  octs.len.go(s, 0n)

# one step of the take: the end, or one character more, last first
def octs.take.step(
  short: Bool,
  h: Char,
  taken: String,
  rest: String -> String
) -> String:
  match short:
    case True{}:
      String.reverse(taken)
    case False{}:
      rest(SCon{h, taken})

# the front of a string that is this many bytes of UTF-8, after what is
# taken so far, last first
def octs.take.go(s: String, +n: Nat, +taken: String) -> String:
  match s:
    case SNil{}:
      String.reverse(taken)
    case SCon{+h, t}:
      +w = octs.width(Char.to_u32(h))
      octs.take.step(Nat.is_lt(n, w), h, taken,
        more => octs.take.go(t, Nat.sub(n, w), more))

# the front of a string that is this many bytes of UTF-8
def octs.take(s: String, +n: Nat) -> String:
  octs.take.go(s, n, "")

# one step of the drop
def octs.drop.step(
  short: Bool,
  h: Char,
  t: String,
  rest: Unit -> String
) -> String:
  match short:
    case True{}:
      SCon{h, t}
    case False{}:
      rest(Unit{})

# the rest of a string after this many bytes of UTF-8
def octs.drop(s: String, +n: Nat) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      +w = octs.width(Char.to_u32(h))
      octs.drop.step(Nat.is_lt(n, w), h, t, _u => octs.drop(t, Nat.sub(n, w)))

# a decimal digit's value, or 10 when the character is not a digit
def digits.val.of(+u: U32) -> U32:
  Bool.pick(U32, Bool.and(U32.is_ge(u, 48), U32.is_le(u, 57)), U32.sub(u, 48), 10)

# a decimal digit's value, or 10 when the character is not a digit
def digits.val(c: Char) -> U32:
  digits.val.of(Char.to_u32(c))

# accept one digit and keep reading, or stop when it is not a digit
def digits.step(ok: Bool, next: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match ok:
    case False{}:
      None{}
    case True{}:
      next(Unit{})

# read a decimal token without building Base's Nat.read ceiling
def digits.go(s: String, +acc: Nat, left: Nat) -> Maybe<&2, Nat>:
  match s left:
    case _ 0n:
      None{}
    case SNil{} 1n+k:
      Some{acc}
    case SCon{+h, t} 1n+k:
      +d = digits.val(h)
      digits.step(U32.is_lt(d, 10),
        _u => digits.go(t, Nat.add(Nat.mul(acc, 10n), U32.to_nat(d)), k))

# a decimal (Content-Length, max-age): one or more digits, at most 13 of them
# after the leading zeros (laws/DecimalsReadUpTo13Digits.bend). Anything else
# is none. digits.go adds one digit more before it refuses a longer number, and
# 14 digits are the most that cannot pass 2^48 - 1, where Bend's runtime ends
# the process.
def digits.read(s: String) -> Maybe<&2, Nat>:
  match s:
    case SNil{}:
      None{}
    case SCon{h, t}:
      digits.go(zeros.bare(SCon{h, t}), 0n, 14n)

# one step of the count: a character wider than what is still asked for
# means the string is longer
def octs.has.step(short: Bool, rest: Unit -> Bool) -> Bool:
  match short:
    case True{}:
      True{}
    case False{}:
      rest(Unit{})

# whether a string is at least this many bytes of UTF-8, walking no further
# than that many (octs.len walks all of it)
def octs.has(s: String, +n: Nat) -> Bool:
  match s:
    case SNil{}:
      Nat.is_ge(0n, n)
    case SCon{+h, t}:
      +w = octs.width(Char.to_u32(h))
      octs.has.step(Nat.is_lt(n, w), _u => octs.has(t, Nat.sub(n, w)))

# a non-zero chunk has its data and the following CRLF
def chunks.ready(+after: String, +n: Nat) -> Bool:
  Bool.and(octs.has(after, Nat.add(n, 2n)),
    String.starts_with(octs.drop(after, n), "\r\n"))

# the next scan step, or why this chunk header is not usable
type Next is Data:
  Stop{}
  Go{cut: Cut}
  Reject{why: String}

# one chunk header: reject non-hex sizes, stop on the 0 chunk, else continue
def chunks.next.of(zero: Bool, ready: Bool, +after: String, +n: Nat) -> Next:
  match zero ready:
    case True{} _:
      Stop{}
    case False{} False{}:
      Reject{"the chunked body stopped short"}
    case False{} True{}:
      Go{divide(octs.drop(after, Nat.add(n, 2n)), "\r\n")}

# why a chunk-size line that is no usable size is refused (hex.well)
def chunk.bad() -> String:
  "chunk size is not a hexadecimal number of at most 11 digits"

# hex check, then the length
def chunks.next.hex(+before: String, +after: String, ok: Bool) -> Next:
  match ok:
    case False{}:
      Reject{chunk.bad()}
    case True{}:
      +n = hexlen(before)
      chunks.next.of(Nat.is_eq(n, 0n), chunks.ready(after, n), after, n)

# classify one chunk header (RFC 9112 §7.1)
def chunks.next(+before: String, +after: String) -> Next:
  chunks.next.hex(before, after, hex.well(chunks.token(before)))

# what a chunk-size line says, before the octets after it are looked at
# (RFC 9112 §7.1): not a size, the last chunk, or a chunk of n octets
type Size is Data:
  SizeBad{why: String}
  SizeLast{}
  SizeData{n: Nat}

# a size that is hex: the last chunk when it is 0
def chunk.size.n(+n: Nat, zero: Bool) -> Size:
  match zero:
    case True{}:
      SizeLast{}
    case False{}:
      SizeData{n}

# a chunk-size line once it is known whether its size is hex
def chunk.size.of(+before: String, ok: Bool) -> Size:
  match ok:
    case False{}:
      SizeBad{chunk.bad()}
    case True{}:
      +n = hexlen(before)
      chunk.size.n(n, Nat.is_eq(n, 0n))

# what a chunk-size line says (extensions after `;` ignored)
def chunk.size(+before: String) -> Size:
  chunk.size.of(before, hex.well(chunks.token(before)))

# why a chunk whose octets and CRLF have not all arrived is torn
def chunk.short() -> String:
  "the chunked body stopped short"

# a chunk of n octets: on to the next chunk header once its octets and CRLF
# are there
def chunk.next.data(+after: String, +n: Nat, ready: Bool) -> Next:
  match ready:
    case False{}:
      Reject{chunk.short()}
    case True{}:
      Go{divide(octs.drop(after, Nat.add(n, 2n)), "\r\n")}

# the decoder's step for what a chunk-size line says and the text after it
def chunk.next(z: Size, +after: String) -> Next:
  match z:
    case SizeBad{why}:
      Reject{why}
    case SizeLast{}:
      Stop{}
    case SizeData{+n}:
      chunk.next.data(after, n, chunks.ready(after, n))

# apply one scan step
def chunks.scan.step(
  step: Next,
  rest: Cut -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match step:
    case Stop{}:
      None{}
    case Reject{why}:
      Some{why}
    case Go{cut}:
      rest(cut)

# none when every chunk is whole and the 0 chunk is reached, else why the
# body is torn; one that ends before its 0 chunk was cut short (RFC 9112 §8)
# (laws/ChunkedBodyNeedsLastChunk.bend)
def chunks.scan(fuel: Nat, c: Cut) -> Maybe<&2, String>:
  match fuel c:
    case 0n _:
      Some{"the chunked body is truncated"}
    case 1n+f NoCut{}:
      Some{chunk.short()}
    case 1n+f Cut{before, +after}:
      chunks.scan.step(chunks.next(before, after), cut => chunks.scan(f, cut))

# a zero chunk ends the body; anything after it is a trailer (RFC 9112 §7.1)
def chunks.more(
  +n: Nat,
  +after: String,
  rest: Unit -> String,
  zero: Bool
) -> String:
  match zero:
    case True{}:
      ""
    case False{}:
      octs.take(after, n)
        ++ rest(Unit{})

# a chunked body put back together (RFC 9112 §7.1)
def chunks(fuel: Nat, c: Cut) -> String:
  match fuel c:
    case 0n _:
      ""
    case 1n+f NoCut{}:
      ""
    case 1n+f Cut{before, +after}:
      +n = hexlen(before)
      chunks.more(n, after,
        _u => chunks(f, divide(octs.drop(after, Nat.add(n, 2n)), "\r\n")),
        Nat.is_eq(n, 0n))

# `chunks` holds a call for every chunk, and a JavaScript build runs out of
# stack some thousands of them in; `chunks.loop` keeps the chunks read, the
# last first, and puts them together at the end
# (proofs/LongWalksAreLoops.bend proves it gives what `chunks` gives)
def chunks.join(read: List<&2, String>, tail: String) -> String:
  match read:
    case []:
      tail
    case chunk <> before:
      chunks.join(before, chunk ++ tail)

# one chunk header: the 0 chunk ends the body
def chunks.on(
  +after: String,
  +n: Nat,
  read: List<&2, String>,
  zero: Bool,
  rest: List<&2, String> -> String
) -> String:
  match zero:
    case True{}:
      chunks.join(read, "")
    case False{}:
      rest(octs.take(after, n) <> read)

# the walk of `chunks`, from where `read` has been
def chunks.loop(fuel: Nat, c: Cut, read: List<&2, String>) -> String:
  match fuel c:
    case 0n _:
      chunks.join(read, "")
    case 1n+f NoCut{}:
      chunks.join(read, "")
    case 1n+f Cut{before, +after}:
      +n = hexlen(before)
      chunks.on(after, n, read, Nat.is_eq(n, 0n),
        r => chunks.loop(f, divide(octs.drop(after, Nat.add(n, 2n)), "\r\n"),
          r))

# a Transfer-Encoding: chunked body as the octets it stands for
def dechunk(+s: String) -> String:
  chunks.loop(String.length(s), divide(s, "\r\n"), [])

# whether a line starts with a prefix, once in lower case: a head line names a
# header when it starts with the name and a colon (field names are
# case-insensitive: RFC 9110 §5.1)
def head.opens(prefix: String, line: String) -> Bool:
  match prefix line:
    case SNil{} _:
      True{}
    case SCon{p, pt} SNil{}:
      False{}
    case SCon{p, pt} SCon{c, ct}:
      Safe.all.step(Char.is_eq(Char.to_lower(c), p), _u => head.opens(pt, ct))

# a space or a tab, HTTP's only whitespace within a line (RFC 9110 §5.6.3)
def blank(+c: Char) -> Bool:
  Bool.or(Char.is_eq(c, ' '), Char.is_eq(c, '\t'))

# one step of the skip
def blanks.skip.step(sp: Bool, h: Char, t: String, rest: Unit -> String) -> String:
  match sp:
    case True{}:
      rest(Unit{})
    case False{}:
      SCon{h, t}

# a text without the blanks it starts with
def blanks.skip(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      blanks.skip.step(blank(h), h, t, _u => blanks.skip(t))

# a text without the blanks it ends with
def blanks.cut(s: String) -> String:
  String.reverse(blanks.skip(String.reverse(s)))

# a text without the blanks around it
def blanks.trim(s: String) -> String:
  blanks.cut(blanks.skip(s))

# a line's text back to front without the CR of its line end
def line.end.step(cr: Bool, h: Char, t: String) -> String:
  match cr:
    case True{}:
      t
    case False{}:
      SCon{h, t}

# the same, once its last character is known
def line.end(r: String) -> String:
  match r:
    case SNil{}:
      SNil{}
    case SCon{+h, t}:
      line.end.step(Char.is_eq(h, '\r'), h, t)

# what follows a field name's colon as its value: without the line's CR and
# the blanks around it. Other characters String.trim would drop, such as a
# vertical tab, stay, so that no value reads as a length or a coding that
# another reader of the same message does not see (RFC 9110 §5.5).
def field.value(s: String) -> String:
  String.reverse(blanks.skip(line.end(String.reverse(blanks.skip(s)))))

# this line's field value
def head.value(h: String, name: String) -> String:
  field.value(String.drop(h, Nat.add(String.length(name), 1n)))

# cons a value when the line is the header asked for
def head.values.cons(
  hit: Bool,
  value: Unit -> String,
  rest: Unit -> List<&2, String>
) -> List<&2, String>:
  match hit:
    case False{}:
      rest(Unit{})
    case True{}:
      value(Unit{}) <> rest(Unit{})

# the same, given how a line of that header starts
def head.values.by(
  ls: List<&2, String>,
  +name: String,
  +opens: String
) -> List<&2, String>:
  match ls:
    case []:
      []
    case +h <> t:
      head.values.cons(head.opens(opens, h), _u => head.value(h, name),
        _v => head.values.by(t, name, opens))

# a head's lines after its first, which are its header fields: a request line
# or a status line is none, whatever it holds (laws/FirstLineIsNoHeader.bend)
def head.rest(ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case []:
      []
    case _ <> t:
      t

# every value a head gave a header, in order (RFC 9112 §6.3 lists Content-Length)
def head.values(ls: List<&2, String>, +name: String) -> List<&2, String>:
  head.values.by(ls, name, name ++ ":")

# --- a response's header names (laws/ResponseNamesReadWithoutBlanks.bend) ---

# one character of a line's name: its first colon ends the name, and the
# blanks before it are dropped; blanks before anything else are kept
def name.tight.step(
  colon: Bool,
  sp: Bool,
  +h: Char,
  +t: String,
  +held: String,
  rest: String -> String
) -> String:
  match colon:
    case True{}:
      SCon{h, t}
    case False{}:
      match sp:
        case True{}:
          rest(held ++ SCon{h, ""})
        case False{}:
          held ++ SCon{h, rest("")}

# a header line without the blanks before its first colon; `held` are the
# blanks just walked past
def name.tight(line: String, +held: String) -> String:
  match line:
    case SNil{}:
      held
    case SCon{+h, +t}:
      name.tight.step(Char.is_eq(h, ':'), blank(h), h, t, held,
        r => name.tight(t, r))

# name.tight.on for the loop: `done` is the name walked (the last first), and
# `held` the blanks just passed (the last first)
def name.trim.on(
  colon: Bool,
  sp: Bool,
  +h: Char,
  +t: String,
  held: String,
  done: String,
  rest: String -> String -> String
) -> String:
  match colon:
    case True{}:
      rev.onto(done, SCon{h, t})
    case False{}:
      match sp:
        case True{}:
          rest(SCon{h, held})(done)
        case False{}:
          rest("")(SCon{h, rev.onto(rev.onto(held, ""), done)})

# name.tight as one loop (laws/LongWalksAreLoops.bend)
def name.trim(line: String, held: String, done: String) -> String:
  match line:
    case SNil{}:
      rev.onto(done, rev.onto(held, ""))
    case SCon{+h, +t}:
      name.trim.on(Char.is_eq(h, ':'), blank(h), h, t, held, done,
        x => d => name.trim(t, x, d))

# every line so
def lines.tight(ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case []:
      []
    case h <> t:
      name.trim(h, "", "") <> lines.tight(t)

# a response head's lines, all but its status line so
def head.tight(ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case []:
      []
    case h <> t:
      h <> lines.tight(t)

# a response head's lines. A server that writes `Content-Length : 5` is read
# as it means: RFC 9112 §5.1 has a proxy remove that whitespace from a
# response, so a client behind one sees the field. A request with such a line
# is refused (head.fault.lines).
def head.lines(before: String) -> List<&2, String>:
  head.tight(String.lines(before))

# --- which transfer coding is the last (laws/ChunkedOnlyWhenLastCoding.bend) ---

# what a message's Transfer-Encoding fields say of its framing (RFC 9112
# §6.3): there are none, chunked is the last coding applied, or some other
# text stands there
type Coding is Data:
  NoCoding{}
  ByChunks{}
  OtherCoding{}

# a list's item, unless it is empty (RFC 9110 §5.6.1.2: empty items are
# ignored)
def coding.step(empty: Bool, item: String, sofar: String) -> String:
  match empty:
    case True{}:
      sofar
    case False{}:
      item

# the last item of a comma list, or `sofar` when it has none
def coding.last(items: List<&2, String>, sofar: String) -> String:
  match items:
    case []:
      sofar
    case h <> t:
      +item = String.to_lower(blanks.trim(h))
      coding.last(t, coding.step(String.is_empty(item), item, sofar))

# the last item of all the fields, which are one list (RFC 9110 §5.3)
def coding.final(vs: List<&2, String>, sofar: String) -> String:
  match vs:
    case []:
      sofar
    case v <> t:
      coding.final(t, coding.last(String.split(v, ','), sofar))

# a last coding, by whether it is chunked
def coding.of(chunked: Bool) -> Coding:
  match chunked:
    case True{}:
      ByChunks{}
    case False{}:
      OtherCoding{}

# what the values of the Transfer-Encoding fields say
def coding.read(vs: List<&2, String>) -> Coding:
  match vs:
    case []:
      NoCoding{}
    case h <> t:
      coding.of(String.eq(coding.final(h <> t, ""), "chunked"))

# what a head's Transfer-Encoding fields say
def head.coding(ls: List<&2, String>) -> Coding:
  coding.read(head.values(ls, "transfer-encoding"))

# a field value still holding a line break is obs-fold, which we refuse
def field.folded(+value: String) -> Bool:
  Bool.or(String.contains(value, "\n"), String.contains(value, "\r"))

# a trimmed field value, or none when it still contains obs-fold
def field.keep(name: String, +value: String, folded: Bool) -> Maybe<&2, Header>:
  match folded:
    case True{}:
      None{}
    case False{}:
      Some{H{name, value}}

# name and trimmed value from a cut at the first colon
def head.from_kept(before: String, +after: String) -> Maybe<&2, Header>:
  +value = String.trim(after)
  field.keep(before, value, field.folded(value))

# one header line as a Header, or none when it has no colon
def head.from_cut(c: Cut) -> Maybe<&2, Header>:
  match c:
    case NoCut{}:
      None{}
    case Cut{before, after}:
      head.from_kept(before, after)

# `t` divided at its first colon, or at the character c before it when that is
# the colon; `hit` says whether it is
def colon.go(t: String, c: Char, hit: Bool) -> Cut:
  match t hit:
    case _ True{}:
      Cut{"", t}
    case SNil{} False{}:
      NoCut{}
    case SCon{Chr{+d}, u} False{}:
      divide.push(c, colon.go(u, Chr{d}, U32.is_eq(d, 58)))

# divide(s, ":") comparing codes, with nothing built to compare them
# (laws/HeaderLineCutAtItsColon.bend)
def colon.cut(s: String) -> Cut:
  match s:
    case SNil{}:
      NoCut{}
    case SCon{Chr{+c}, t}:
      colon.go(t, Chr{c}, U32.is_eq(c, 58))

# one header line as a Header, or none when it has no colon
def head.line(h: String) -> Maybe<&2, Header>:
  head.from_cut(colon.cut(h))

# prepend a parsed header when present
def head.cons(m: Maybe<&2, Header>, rest: List<&2, Header>) -> List<&2, Header>:
  match m:
    case None{}:
      rest
    case Some{hdr}:
      hdr <> rest

# header lines after the status line as a list of fields
def head.list(ls: List<&2, String>) -> List<&2, Header>:
  match ls:
    case []:
      []
    case h <> t:
      head.cons(head.line(h), head.list(t))

# one request header line
def header.line(h: Header) -> String:
  match h:
    case H{name, value}:
      name ++ ": " ++ value ++ "\r\n"

# the value when this field is the one asked for
def headers.find.pick(value: String, hit: Bool, rest: Unit -> String) -> String:
  match hit:
    case True{}:
      value
    case False{}:
      rest(Unit{})

# case-insensitive field lookup (RFC 9110 §5.1)
def headers.find.go(hs: List<&2, Header>, +name: String) -> String:
  match hs:
    case []:
      ""
    case H{n, v} <> t:
      headers.find.pick(v, String.eq(String.to_lower(n), name),
        _u => headers.find.go(t, name))

# the value of a field, "" when it is absent
def headers.find(hs: List<&2, Header>, +name: String) -> String:
  headers.find.go(hs, String.to_lower(name))

# extra headers rendered in order
def headers.lines(hs: List<&2, Header>) -> String:
  match hs:
    case []:
      ""
    case h <> t:
      header.line(h) ++ headers.lines(t)

# one field of a reply, with each CR, LF and NUL in it as a space
def header.flat(h: Header) -> Header:
  match h:
    case H{name, value}:
      H{Safe.flat(name), Safe.flat(value)}

# a reply's fields as they are written: a field stays on its own line
# whatever its name and value hold (laws/ReplyFieldsKeepTheirLine.bend)
def headers.flat(hs: List<&2, Header>) -> List<&2, Header>:
  match hs:
    case []:
      []
    case h <> t:
      header.flat(h) <> headers.flat(t)

# the Content-Length field for n octets, unless there is to be none
def clen.field(+n: Nat, none: Bool) -> List<&2, Header>:
  match none:
    case True{}:
      []
    case False{}:
      [H{"Content-Length", Nat.show(n)}]

# the Content-Length line for n octets, unless there is to be none
def clen.line(+n: Nat, none: Bool) -> String:
  headers.lines(clen.field(n, none))

# whether a request's method gives content a meaning, so that a server expects
# to hear how much there is (RFC 9110 §9.3.3, §9.3.4, RFC 5789 §2)
def method.takes_content(+method: String) -> Bool:
  Bool.or(String.eq(method, "POST"),
    Bool.or(String.eq(method, "PUT"), String.eq(method, "PATCH")))

# whether a request with n octets of content says nothing of its length: there
# is none, and its method does not lead a server to expect any (RFC 9110 §8.6)
def clen.unsaid(method: String, n: Nat) -> Bool:
  Bool.and(Nat.is_eq(n, 0n), Bool.not(method.takes_content(method)))

# the fields a request names: the ones ezhttp writes a default for, the ones
# it always computes, and every other (laws/RequestHeaderFieldsOrdered.bend)
type Field is Data:
  FHost{}
  FAgent{}
  FAccept{}
  FConn{}
  FClen{}
  FOther{}

# a field's place in the order above
def field.rank(f: Field) -> U32:
  match f:
    case FHost{}:
      0
    case FAgent{}:
      1
    case FAccept{}:
      2
    case FConn{}:
      3
    case FClen{}:
      4
    case FOther{}:
      5

# whether two fields are the same one
def field.same(a: Field, b: Field) -> Bool:
  U32.is_eq(field.rank(a), field.rank(b))

# a lower-case name that is not content-length
def field.of.clen(hit: Bool) -> Field:
  match hit:
    case True{}:
      FClen{}
    case False{}:
      FOther{}

# a lower-case name that is not connection
def field.of.conn(hit: Bool, +l: String) -> Field:
  match hit:
    case True{}:
      FConn{}
    case False{}:
      field.of.clen(String.eq(l, "content-length"))

# a lower-case name that is not accept
def field.of.accept(hit: Bool, +l: String) -> Field:
  match hit:
    case True{}:
      FAccept{}
    case False{}:
      field.of.conn(String.eq(l, "connection"), l)

# a lower-case name that is not user-agent
def field.of.agent(hit: Bool, +l: String) -> Field:
  match hit:
    case True{}:
      FAgent{}
    case False{}:
      field.of.accept(String.eq(l, "accept"), l)

# a lower-case name that is not host
def field.of.host(hit: Bool, +l: String) -> Field:
  match hit:
    case True{}:
      FHost{}
    case False{}:
      field.of.agent(String.eq(l, "user-agent"), l)

# the field a lower-case name names
def field.of(+l: String) -> Field:
  field.of.host(String.eq(l, "host"), l)

# the field a name names, compared case-insensitively (RFC 9110 §5.1)
def field.name(name: String) -> Field:
  field.of(String.to_lower(name))

# the field a header line names
def header.field(h: Header) -> Field:
  match h:
    case H{name, value}:
      field.name(name)

# keep a header in front of the rest, or not
def fields.put(
  keep: Bool,
  h: Header,
  rest: List<&2, Header>
) -> List<&2, Header>:
  match keep:
    case True{}:
      h <> rest
    case False{}:
      rest

# the headers that name one field, in order
def fields.of(+f: Field, hs: List<&2, Header>) -> List<&2, Header>:
  match hs:
    case []:
      []
    case +h <> t:
      fields.put(field.same(f, header.field(h)), h, fields.of(f, t))

# the caller's fields of a name, or the default when it gave none
def fields.or(
  given: List<&2, Header>,
  dflt: List<&2, Header>
) -> List<&2, Header>:
  match given:
    case []:
      dflt
    case h <> t:
      h <> t

# a request's header fields for a body of n octets, with this Connection
# value: Host, User-Agent and Accept (the caller's, or the default),
# Connection, the caller's other fields, Content-Length.
# A caller's Connection or Content-Length is not sent: the client decides
# what becomes of the connection, and the body's length is computed.
def request.fields.on(
  method: String,
  conn: String,
  host: String,
  +hs: List<&2, Header>,
  +n: Nat
) -> List<&2, Header>:
  List.append(&2, Header, fields.or(fields.of(FHost{}, hs), [H{"Host", host}]),
    List.append(&2, Header,
      fields.or(fields.of(FAgent{}, hs), [H{"User-Agent", "ezhttp"}]),
      List.append(&2, Header,
        fields.or(fields.of(FAccept{}, hs), [H{"Accept", "*/*"}]),
        H{"Connection", conn}
          <> List.append(&2, Header, fields.of(FOther{}, hs),
            clen.field(n, clen.unsaid(method, n))))))

# a request's header fields for a body of n octets, on a connection of its
# own: Connection: close lets the connection's end frame the response when no
# Content-Length / chunked framing applies (RFC 9112 §9.6 / §6.3)
def request.fields.n(
  method: String,
  host: String,
  hs: List<&2, Header>,
  n: Nat
) -> List<&2, Header>:
  request.fields.on(method, "close", host, hs, n)

# a request's header fields for a text body: the fields for its UTF-8 octets
def request.fields(
  method: String,
  host: String,
  +hs: List<&2, Header>,
  +body: String
) -> List<&2, Header>:
  request.fields.n(method, host, hs, utf8.len(body))

# a request-line and headers (RFC 9112 §3, §5). Absolute-path request-target
# (RFC 9112 §3.2.1); the fields are request.fields'.
def request(
  +method: String,
  host: String,
  path: String,
  headers: List<&2, Header>,
  +body: String
) -> String:
  method ++ " " ++ path ++ " HTTP/1.1\r\n"
    ++ headers.lines(request.fields(method, host, headers, body))
    ++ "\r\n"
    ++ body

# the port a scheme implies: 443 for a secure one, 80 otherwise (RFC 9110
# §4.2.1, §4.2.2)
def port.dflt(secure: Bool) -> U32:
  match secure:
    case True{}:
      443
    case False{}:
      80

# the Host field value once it is known whether the port is the default
def authority.of(host: String, +port: U32, dflt: Bool) -> String:
  match dflt:
    case True{}:
      host
    case False{}:
      host ++ ":" ++ U32.show(port)

# the Host field value: the host, and the port after a colon unless it is the
# scheme's default (RFC 9110 §7.2)
def authority(secure: Bool, host: String, +port: U32) -> String:
  authority.of(host, port, U32.is_eq(port, port.dflt(secure)))

# the request a client sends to host and port, over TLS when secure
def request.at(
  method: String,
  secure: Bool,
  host: String,
  port: U32,
  path: String,
  headers: List<&2, Header>,
  body: String
) -> String:
  request(method, authority(secure, host, port), path, headers, body)

# the request text for a body of n octets that is sent after it as its own
# octets: the request line, the fields for n octets, and the blank line
def request.head(
  +method: String,
  host: String,
  path: String,
  headers: List<&2, Header>,
  +n: Nat
) -> String:
  method ++ " " ++ path ++ " HTTP/1.1\r\n"
    ++ headers.lines(request.fields.n(method, host, headers, n))
    ++ "\r\n"

# the request text a client sends to host and port ahead of n octets
def request.head.at(
  method: String,
  secure: Bool,
  host: String,
  port: U32,
  path: String,
  headers: List<&2, Header>,
  n: Nat
) -> String:
  request.head(method, authority(secure, host, port), path, headers, n)

# a GET that asks for its connection to be kept (laws/KeptGetIsAGet.bend)
def request.kept(
  secure: Bool,
  host: String,
  port: U32,
  path: String,
  headers: List<&2, Header>
) -> String:
  "GET " ++ path ++ " HTTP/1.1\r\n"
    ++ headers.lines(request.fields.on("GET", "keep-alive",
      authority(secure, host, port), headers, 0n))
    ++ "\r\n"

# GET with optional headers
def get_req(host: String, path: String, headers: List<&2, Header>) -> String:
  request("GET", host, path, headers, "")

# HEAD with optional headers (RFC 9110 §9.3.2): same as GET, no body
def head_req(host: String, path: String, headers: List<&2, Header>) -> String:
  request("HEAD", host, path, headers, "")

# POST with body and optional headers
def post_req(
  host: String,
  path: String,
  headers: List<&2, Header>,
  body: String
) -> String:
  request("POST", host, path, headers, body)

# PUT with body and optional headers (RFC 9110 §9.3.4)
def put_req(
  host: String,
  path: String,
  headers: List<&2, Header>,
  body: String
) -> String:
  request("PUT", host, path, headers, body)

# DELETE with body and optional headers (RFC 9110 §9.3.5)
def delete_req(
  host: String,
  path: String,
  headers: List<&2, Header>,
  body: String
) -> String:
  request("DELETE", host, path, headers, body)

# OPTIONS with optional headers (RFC 9110 §9.3.7). No request body.
def options_req(host: String, path: String, headers: List<&2, Header>) -> String:
  request("OPTIONS", host, path, headers, "")

# GET, HEAD, and OPTIONS are safe (RFC 9110 §9.2.1). Tokens are case-sensitive.
def method.safe(+method: String) -> Bool:
  Bool.or(String.eq(method, "GET"),
    Bool.or(String.eq(method, "HEAD"), String.eq(method, "OPTIONS")))

# safe methods, plus PUT and DELETE, are idempotent (RFC 9110 §9.2.2)
def method.idempotent(+method: String) -> Bool:
  Bool.or(method.safe(method),
    Bool.or(String.eq(method, "PUT"), String.eq(method, "DELETE")))

# the rest of a token once this character is known
def token.ok.step(space: Bool, rest: Unit -> Bool) -> Bool:
  match space:
    case True{}:
      False{}
    case False{}:
      rest(Unit{})

# a bearer token has no whitespace (RFC 6750 §2.1)
def token.ok(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{h, t}:
      token.ok.step(Char.is_space(h), _u => token.ok(t))

# origin-form request-target: absolute-path, optional query (RFC 9112 §3.2.1)
def target.origin(path: String) -> Bool:
  String.starts_with(path, "/")

# asterisk-form is only `*` and only for OPTIONS (RFC 9112 §3.2.4)
def target.asterisk(method: String, star: Bool) -> Bool:
  match star:
    case False{}:
      False{}
    case True{}:
      String.eq(method, "OPTIONS")

# --- absolute-form (RFC 9112 §3.2.2, laws/AbsoluteFormTargetAccepted.bend) ---

# the rest of the prefix, when this character is its next
def target.same(
  same: Bool,
  rest: Unit -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match same:
    case False{}:
      None{}
    case True{}:
      rest(Unit{})

# what follows a prefix, which is in lower case, read in any case
def target.after(prefix: String, s: String) -> Maybe<&2, String>:
  match prefix s:
    case SNil{} rest:
      Some{rest}
    case SCon{_, _} SNil{}:
      None{}
    case SCon{p, ps} SCon{c, cs}:
      target.same(Char.is_eq(Char.to_lower(c), p), _u => target.after(ps, cs))

# whether a character ends a URI's authority
def target.ends(+c: Char) -> Bool:
  Bool.or(Char.is_eq(c, '/'), Char.is_eq(c, '?'))

# a URI's authority, and its path and query
type Cut2 is Data:
  Aim{authority: String, rest: String}

# a cut with one more character of authority before it
def target.cut.with(c: Char, cut: Cut2) -> Cut2:
  Aim{authority, rest} = cut
  Aim{SCon{c, authority}, rest}

# the cut, given whether the authority ends here
def target.cut.at(
  ends: Bool,
  c: Char,
  cs: String,
  more: Unit -> Cut2
) -> Cut2:
  match ends:
    case True{}:
      Aim{"", SCon{c, cs}}
    case False{}:
      target.cut.with(c, more(Unit{}))

# cuts what follows `://` before its first `/` or `?`
def target.cut(s: String) -> Cut2:
  match s:
    case SNil{}:
      Aim{"", ""}
    case SCon{+c, +cs}:
      target.cut.at(target.ends(c), c, cs, _u => target.cut(cs))

# whether an authority has an `@`, and so names a user. Not String.contains,
# here or String.to_lower below: a use of either here makes the compiler pay
# for theirs on every request's header fields
def target.user(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{c, cs}:
      Bool.or(Char.is_eq(c, '@'), target.user(cs))

# whether an authority names a host and no user (RFC 9110 §4.2)
def target.named(+authority: String) -> Bool:
  match authority:
    case SNil{}:
      False{}
    case SCon{c, _}:
      Bool.and(Bool.not(Char.is_eq(c, ':')),
        Bool.not(target.user(authority)))

# an authority and the rest, when it names a host
def target.hosted(cut: Cut2, named: Bool) -> Maybe<&2, Cut2>:
  match named:
    case False{}:
      None{}
    case True{}:
      Some{cut}

# a cut, when its authority names a host
def target.checked(cut: Cut2) -> Maybe<&2, Cut2>:
  Aim{+authority, rest} = cut
  target.hosted(Aim{authority, rest}, target.named(authority))

# the parts of an `http` or `https` URI, given what follows its scheme
def target.parts(after: Maybe<&2, String>) -> Maybe<&2, Cut2>:
  match after:
    case None{}:
      None{}
    case Some{s}:
      target.checked(target.cut(s))

# what follows `http://`, else what follows `https://`
def target.scheme(
  http: Maybe<&2, String>,
  https: Unit -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match http:
    case Some{s}:
      Some{s}
    case None{}:
      https(Unit{})

# the parts of an absolute-form target of `http` or `https`
def target.absolute(+target: String) -> Maybe<&2, Cut2>:
  target.parts(target.scheme(target.after("http://", target),
    _u => target.after("https://", target)))

# what an absolute-form target asks for, given its path and query: a path
# that is empty is `/`, or `*` for an OPTIONS with no query (RFC 9112 §3.2.4)
def target.asked(method: String, rest: String) -> String:
  match rest:
    case SNil{}:
      Bool.pick(String, String.eq(method, "OPTIONS"), "*", "/")
    case SCon{+c, +cs}:
      Bool.pick(String, Char.is_eq(c, '?'), SCon{'/', SCon{c, cs}},
        SCon{c, cs})

# whether a prefix was the whole text
def target.whole(after: Maybe<&2, String>) -> Bool:
  match after:
    case None{}:
      False{}
    case Some{rest}:
      String.is_empty(rest)

# the fields, this one left out when it is a Host
def target.unhosted.at(
  is_host: Bool,
  h: Header,
  rest: List<&2, Header>
) -> List<&2, Header>:
  match is_host:
    case True{}:
      rest
    case False{}:
      h <> rest

# the header fields but for Host
def target.unhosted(headers: List<&2, Header>) -> List<&2, Header>:
  match headers:
    case []:
      []
    case H{+name, value} <> rest:
      target.unhosted.at(target.whole(target.after("host", name)),
        H{name, value}, target.unhosted(rest))

# the target and the header fields a request is handed on with
type Aimed is Data:
  Aimed{target: String, headers: List<&2, Header>}

# a request as it is handed on: one in absolute-form has its path and query
# for a target, and the target's authority for its Host, whatever Host it was
# sent with (RFC 9112 §3.2.2)
def target.aimed(
  absolute: Maybe<&2, Cut2>,
  +method: String,
  target: String,
  headers: List<&2, Header>
) -> Aimed:
  match absolute:
    case None{}:
      Aimed{target, headers}
    case Some{cut}:
      Aim{authority, rest} = cut
      Aimed{target.asked(method, rest),
        H{"host", authority} <> target.unhosted(headers)}

# those of a request whose target is one: a path is taken as it is
def target.taken(
  path: Bool,
  +method: String,
  +target: String,
  headers: List<&2, Header>
) -> Aimed:
  match path:
    case True{}:
      Aimed{target, headers}
    case False{}:
      target.aimed(target.absolute(target), method, target, headers)

# whether there is an absolute-form's parts
def target.some(absolute: Maybe<&2, Cut2>) -> Bool:
  match absolute:
    case None{}:
      False{}
    case Some{_}:
      True{}

# a target that is no path: `*`, or else a URI
def target.other(method: String, star: Bool, path: String) -> Bool:
  match star:
    case True{}:
      target.asterisk(method, True{})
    case False{}:
      target.some(target.absolute(path))

# origin-form, OPTIONS asterisk-form, or absolute-form
def target.form(method: String, +path: String, origin: Bool) -> Bool:
  match origin:
    case True{}:
      True{}
    case False{}:
      target.other(method, String.eq(path, "*"), path)

# how a response's body is framed
type Frame is Data:
  Bare{}
  Sized{n: Nat}
  Chunked{}
  Closed{}

# a body against the length its head promised
def parse.short(
  status: U32,
  headers: List<&2, Header>,
  n: Nat,
  body: String,
  short: Bool
) -> Reply:
  match short:
    case True{}:
      Torn{"the response body stopped before its Content-Length"}
    case False{}:
      Reply{status, headers, octs.take(body, n)}

# a body framed by Content-Length (RFC 9110 §8.6 / RFC 9112 §6.3)
def parse.clen(
  status: U32,
  headers: List<&2, Header>,
  +n: Nat,
  +body: String
) -> Reply:
  parse.short(status, headers, n, body, Nat.is_lt(octs.len(body), n))

# every Content-Length text equals the first
def clen.agree.step(same: Bool, rest: Unit -> Bool) -> Bool:
  match same:
    case False{}:
      False{}
    case True{}:
      rest(Unit{})

# the tail of a Content-Length list against the first value
def clen.agree.go(rest: List<&2, String>, +h: String) -> Bool:
  match rest:
    case []:
      True{}
    case x <> r:
      clen.agree.step(String.eq(x, h), _u => clen.agree.go(r, h))

# duplicate Content-Length fields must be the same digits (RFC 9112 §6.3)
def clen.agree(vs: List<&2, String>) -> Bool:
  match vs:
    case []:
      True{}
    case h <> t:
      clen.agree.go(t, h)

# what a message's Content-Length values, all of them alike, say of its body:
# nothing, as there are none; its length; or no length that can be read
type Length is Data:
  NoLength{}
  Length{n: Nat}
  BadLength{}

# a Content-Length value read
def clen.value(m: Maybe<&2, Nat>) -> Length:
  match m:
    case None{}:
      BadLength{}
    case Some{n}:
      Length{n}

# what Content-Length values that agree say
def clen.read(vs: List<&2, String>) -> Length:
  match vs:
    case []:
      NoLength{}
    case h <> t:
      clen.value(digits.read(h))

# why a message whose Content-Length cannot be read is refused: without it
# there is no telling where its body ends (RFC 9112 §6.3 item 5)
def clen.bad() -> String:
  "Content-Length is not a number of at most 13 digits"

# whether any Content-Length field was present
def clen.any(vs: List<&2, String>) -> Bool:
  match vs:
    case []:
      False{}
    case h <> t:
      True{}

# a chunked body, or why the chunk framing was rejected
def parse.chunked(
  status: U32,
  headers: List<&2, Header>,
  body: String,
  bad: Maybe<&2, String>
) -> Reply:
  match bad:
    case None{}:
      Reply{status, headers, dechunk(body)}
    case Some{why}:
      Torn{why}

# scan chunk sizes, then decode when they are hex and closed by 0
def parse.chunks(status: U32, headers: List<&2, Header>, +body: String) -> Reply:
  parse.chunked(status, headers, body,
    chunks.scan(String.length(body), divide(body, "\r\n")))

# --- a response planned from its head (laws/HeadPlannedBeforeBody.bend) ---

# what a final head says of its response, before its body is touched: torn,
# or its status, its fields and how its body is framed
type Plan is Data:
  Unplanned{why: String}
  Planned{status: U32, headers: List<&2, Header>, frame: Frame}

# chunked framing, unless a Content-Length is there too (RFC 9112 §6.3 item 3)
def plan.clash(status: U32, headers: List<&2, Header>, present: Bool) -> Plan:
  match present:
    case True{}:
      Unplanned{"Content-Length and Transfer-Encoding conflict"}
    case False{}:
      Planned{status, headers, Chunked{}}

# Content-Length when it reads as a number, torn when it does not; with none
# the rest of the connection is the body
def plan.len(status: U32, headers: List<&2, Header>, l: Length) -> Plan:
  match l:
    case NoLength{}:
      Planned{status, headers, Closed{}}
    case Length{n}:
      Planned{status, headers, Sized{n}}
    case BadLength{}:
      Unplanned{clen.bad()}

# some other coding runs to the close, and says nothing beside a
# Content-Length (RFC 9112 §6.3 items 3, 4)
def plan.other(status: U32, headers: List<&2, Header>, present: Bool) -> Plan:
  match present:
    case True{}:
      Unplanned{"Content-Length and Transfer-Encoding conflict"}
    case False{}:
      Planned{status, headers, Closed{}}

# chunked framing, or Content-Length, or the rest of the connection
def plan.te(
  status: U32,
  headers: List<&2, Header>,
  te: Coding,
  +lens: List<&2, String>
) -> Plan:
  match te:
    case NoCoding{}:
      plan.len(status, headers, clen.read(lens))
    case ByChunks{}:
      plan.clash(status, headers, clen.any(lens))
    case OtherCoding{}:
      plan.other(status, headers, clen.any(lens))

# disagreeing Content-Length values are torn before framing
def plan.agree(
  status: U32,
  headers: List<&2, Header>,
  te: Coding,
  +lens: List<&2, String>,
  ok: Bool
) -> Plan:
  match ok:
    case False{}:
      Unplanned{"Content-Length values disagree"}
    case True{}:
      plan.te(status, headers, te, lens)

# a final head's plan, its status line read (RFC 9112 §4, §6.3)
def head.plan(m: Maybe<&2, U32>, +ls: List<&2, String>) -> Plan:
  match m:
    case None{}:
      Unplanned{"the response has no status line"}
    case Some{n}:
      +lens = head.values(ls, "content-length")
      plan.agree(n, head.list(ls), head.coding(ls), lens, clen.agree(lens))

# a body under its framing, as the text parse reads it
def plan.body(
  status: U32,
  headers: List<&2, Header>,
  f: Frame,
  +body: String
) -> Reply:
  match f:
    case Bare{}:
      Reply{status, headers, ""}
    case Sized{n}:
      parse.clen(status, headers, n, body)
    case Chunked{}:
      parse.chunks(status, headers, body)
    case Closed{}:
      Reply{status, headers, body}

# a plan carried out on the text after its head
def plan.text(p: Plan, +body: String) -> Reply:
  match p:
    case Unplanned{why}:
      Torn{why}
    case Planned{status, headers, f}:
      plan.body(status, headers, f, body)

# a head whose status line has been read (RFC 9112 §4)
def parse.status(
  m: Maybe<&2, U32>,
  +ls: List<&2, String>,
  body: String
) -> Reply:
  plan.text(head.plan(m, ls), body)

# the status code a head's first line names, if it names one (RFC 9112 §4)
def status.of(ls: List<&2, String>) -> Maybe<&2, U32>:
  U32.read(second(String.split(first(ls), ' ')))

# the head's lines, with the status line read off the first
def parse.head(+ls: List<&2, String>, body: String) -> Reply:
  parse.status(status.of(ls), head.rest(ls), body)

# a response divided into its head and everything after the blank line
# (RFC 9112 §2.1: header section ends at empty line)
def parse.cut(c: Cut) -> Reply:
  match c:
    case NoCut{}:
      Torn{"the response head has no blank line after it"}
    case Cut{before, after}:
      parse.head(head.lines(before), after)

# the status, headers, and body of a raw response
def parse(raw: String) -> Reply:
  parse.cut(divide(raw, "\r\n\r\n"))

# a parsed response on one line, for a test to read
def show(r: Reply) -> String:
  match r:
    case Torn{why}:
      "torn " ++ why
    case Reply{status, headers, body}:
      U32.show(status) ++ " " ++ body

# --- inbound request (server) and outbound response (server) ---

# a request that came apart, or the reason it would not (RFC 9112 §3)
type Request is Data:
  Bad{why: String}
  Request{method: String, target: String, headers: List<&2, Header>,
    body: String}

# a status code and its reason-phrase
type Phrase is Data:
  P{code: U32, text: String}

# the reason-phrases RFC 9110 §15 names (RFC 6585 §4 and §5 for 429 and 431)
def reasons() -> List<&2, Phrase>:
  [P{200, "OK"}, P{201, "Created"}, P{202, "Accepted"}, P{204, "No Content"},
    P{301, "Moved Permanently"}, P{302, "Found"}, P{303, "See Other"},
    P{304, "Not Modified"}, P{307, "Temporary Redirect"},
    P{308, "Permanent Redirect"}, P{400, "Bad Request"},
    P{401, "Unauthorized"}, P{403, "Forbidden"}, P{404, "Not Found"},
    P{405, "Method Not Allowed"}, P{408, "Request Timeout"},
    P{409, "Conflict"}, P{410, "Gone"}, P{413, "Content Too Large"}, P{414, "URI Too Long"},
    P{415, "Unsupported Media Type"},
    P{422, "Unprocessable Content"}, P{429, "Too Many Requests"},
    P{431, "Request Header Fields Too Large"},
    P{500, "Internal Server Error"}, P{501, "Not Implemented"},
    P{502, "Bad Gateway"}, P{503, "Service Unavailable"},
    P{504, "Gateway Timeout"}]

# this phrase when its code is the one asked for, else the rest's
def reason.pick(text: String, hit: Bool, rest: Unit -> String) -> String:
  match hit:
    case True{}:
      text
    case False{}:
      rest(Unit{})

# the phrase a list gives a code, "" when it gives none
def reason.in(ps: List<&2, Phrase>, +code: U32) -> String:
  match ps:
    case []:
      ""
    case P{c, text} <> t:
      reason.pick(text, U32.is_eq(code, c), _u => reason.in(t, code))

# the reason-phrase for a status code (RFC 9112 §4); "" for one not listed
def reason(+code: U32) -> String:
  reason.in(reasons(), code)

# the Connection line of a reply: whether the connection goes on after it
# (RFC 9112 §9.3, §9.6; laws/ReplyEndsWhereItSays.bend)
def conn.line(on: Bool) -> String:
  match on:
    case True{}:
      "Connection: keep-alive\r\n"
    case False{}:
      "Connection: close\r\n"

# the head of a reply whose body is n octets, onto what follows it, with
# whether the connection goes on, and whether Content-Length is left out
def respond.head.with(
  on: Bool,
  +status: U32,
  headers: List<&2, Header>,
  +n: Nat,
  none: Bool,
  rest: String
) -> String:
  "HTTP/1.1 " ++ U32.show(status) ++ " " ++ reason(status) ++ "\r\n"
    ++ conn.line(on)
    ++ headers.lines(headers.flat(headers))
    ++ clen.line(n, none)
    ++ "\r\n"
    ++ rest

# the head of a reply whose body is n octets, onto what follows it; the
# connection ends with it (laws/ReplyHeadFramesBody.bend)
def respond.head.onto(
  +status: U32,
  headers: List<&2, Header>,
  +n: Nat,
  rest: String
) -> String:
  respond.head.with(False{}, status, headers, n, Nat.is_eq(n, 0n), rest)

# the head of a reply whose body is n octets
def respond.head(+status: U32, headers: List<&2, Header>, +n: Nat) -> String:
  respond.head.onto(status, headers, n, "")

# status-line + headers + body (RFC 9112 §4, §5). Connection: close ends the
# exchange after one response.
def respond(+status: U32, headers: List<&2, Header>, +body: String) -> String:
  respond.head.onto(status, headers, utf8.len(body), body)

# 204 and 304 are terminated by the header section (RFC 9110 §15.3.5, §15.4.5)
def status.nocontent(+code: U32) -> Bool:
  Bool.or(U32.is_eq(code, 204), U32.is_eq(code, 304))

# the Transfer-Encoding line of a streamed reply, when it has a body
def te.line(te: Bool) -> String:
  match te:
    case True{}:
      "Transfer-Encoding: chunked\r\n"
    case False{}:
      ""

# the head of a streamed reply, with whether the connection goes on after it:
# chunked unless the status has no body (RFC 9112 §6.1, §7.1;
# laws/StreamedRepliesAreChunked.bend)
def respond.stream.with(
  on: Bool,
  +status: U32,
  headers: List<&2, Header>
) -> String:
  "HTTP/1.1 " ++ U32.show(status) ++ " " ++ reason(status) ++ "\r\n"
    ++ conn.line(on)
    ++ headers.lines(headers.flat(headers))
    ++ te.line(Bool.not(status.nocontent(status)))
    ++ "\r\n"

# the head of a streamed reply; the connection ends with it
def respond.stream(+status: U32, headers: List<&2, Header>) -> String:
  respond.stream.with(False{}, status, headers)

# one lowercase hex digit of a value below 16
def hex.nib(+v: U32) -> Char:
  Char.from_u32(Bool.pick(U32, U32.is_lt(v, 10), U32.add(v, 48),
    U32.add(v, 87)))

# the 4 bits of n at this shift as a hex digit
def hex.at(+n: U32, k: Nat) -> Char:
  hex.nib(U32.and(U32.shrn(n, k), 15))

# a chunk's size as 8 lowercase hex digits, then CRLF (RFC 9112 §7.1)
def chunk.line(+n: U32) -> String:
  SCon{hex.at(n, 28n), SCon{hex.at(n, 24n), SCon{hex.at(n, 20n),
    SCon{hex.at(n, 16n), SCon{hex.at(n, 12n), SCon{hex.at(n, 8n),
      SCon{hex.at(n, 4n), SCon{hex.at(n, 0n), "\r\n"}}}}}}}}

# how a chunk of octets is framed: not at all when it is empty, which would
# end the body, else its size line before it and CRLF after
type Chunk is Data:
  NoChunk{}
  Chunk{line: String}

# the frame of a chunk once it is known whether it is empty
def chunk.frame.of(+n: U32, empty: Bool) -> Chunk:
  match empty:
    case True{}:
      NoChunk{}
    case False{}:
      Chunk{chunk.line(n)}

# the frame of a chunk of n octets (laws/StreamedRepliesAreChunked.bend)
def chunk.frame(+n: U32) -> Chunk:
  chunk.frame.of(n, U32.is_eq(n, 0))

# the last chunk and the end of a chunked body
def chunk.end() -> String:
  "0\r\n\r\n"

# drop a 204/304 body; any other status keeps it
def respond.of.body(
  +status: U32,
  headers: List<&2, Header>,
  body: String,
  drop: Bool
) -> String:
  match drop:
    case True{}:
      respond(status, headers, "")
    case False{}:
      respond(status, headers, body)

# format a structured Reply as a response message
def respond.of(r: Reply) -> String:
  match r:
    case Torn{why}:
      respond(500, [], why)
    case Reply{+status, headers, body}:
      respond.of.body(status, headers, body, status.nocontent(status))

# whether a reply's head leaves out its Content-Length. A connection that goes
# on needs one, of 0 too (RFC 9112 §6.3), except for a bare reply, which has no
# body whatever its head says.
def respond.unsaid(on: Bool, bare: Bool, n: Nat) -> Bool:
  match on:
    case True{}:
      bare
    case False{}:
      Nat.is_eq(n, 0n)

# the head of a reply whose body is n octets, with whether the connection goes
# on and whether the reply is bare (laws/ReplyEndsWhereItSays.bend)
def respond.head.for(
  +on: Bool,
  bare: Bool,
  +status: U32,
  headers: List<&2, Header>,
  +n: Nat
) -> String:
  respond.head.with(on, status, headers, n, respond.unsaid(on, bare, n), "")

# a text reply, with whether the connection goes on and whether the reply is
# bare: then its body is not written (laws/ReplyEndsWhereItSays.bend)
def respond.for(
  +on: Bool,
  bare: Bool,
  +status: U32,
  headers: List<&2, Header>,
  +body: String
) -> String:
  match bare:
    case True{}:
      respond.head.for(on, True{}, status, headers, 0n)
    case False{}:
      +n = utf8.len(body)
      respond.head.with(on, status, headers, n, respond.unsaid(on, False{}, n),
        body)

# s when it holds no CR, LF or NUL, which is what Safe.flat would copy
def reply.flat.or(s: String, clean: Bool) -> String:
  match clean:
    case True{}:
      s
    case False{}:
      Safe.flat(s)

# Safe.flat, with nothing built for a text that is clean
def reply.flat(+s: String) -> String:
  reply.flat.or(s, Safe.value(s))

# headers.lines of headers.flat, onto what follows them
def reply.lines.onto(hs: List<&2, Header>, rest: String) -> String:
  match hs:
    case []:
      rest
    case H{name, value} <> t:
      reply.flat(name) ++ ": " ++ reply.flat(value) ++ "\r\n"
        ++ reply.lines.onto(t, rest)

# clen.line onto what follows it
def reply.clen.onto(+n: Nat, none: Bool, rest: String) -> String:
  match none:
    case True{}:
      rest
    case False{}:
      "Content-Length: " ++ Nat.show(n) ++ "\r\n" ++ rest

# respond.head.with, each character of the fields copied once
# (laws/ReplyHeadWrittenOnce.bend)
def respond.head.with.quick(
  on: Bool,
  +status: U32,
  headers: List<&2, Header>,
  +n: Nat,
  none: Bool,
  rest: String
) -> String:
  "HTTP/1.1 " ++ U32.show(status) ++ " " ++ reason(status) ++ "\r\n"
    ++ conn.line(on)
    ++ reply.lines.onto(headers, reply.clen.onto(n, none, "\r\n" ++ rest))

# respond.for by respond.head.with.quick, which a server uses
def respond.for.quick(
  +on: Bool,
  bare: Bool,
  +status: U32,
  headers: List<&2, Header>,
  +body: String
) -> String:
  match bare:
    case True{}:
      respond.head.with.quick(on, status, headers, 0n,
        respond.unsaid(on, True{}, 0n), "")
    case False{}:
      +n = utf8.len(body)
      respond.head.with.quick(on, status, headers, n,
        respond.unsaid(on, False{}, n), body)

# HEAD carries no message body; any other method keeps the body (RFC 9110 §9.3.2)
def reply.for.pick(reply: Reply, head: Bool) -> Reply:
  match reply head:
    case Torn{why} _:
      Torn{why}
    case Reply{status, headers, body} False{}:
      Reply{status, headers, body}
    case Reply{status, headers, body} True{}:
      Reply{status, headers, ""}

# drop a HEAD response body before it is written
def reply.for(method: String, reply: Reply) -> Reply:
  reply.for.pick(reply, String.eq(method, "HEAD"))

# the method token, or "" when the request did not parse
def method.of(req: Request) -> String:
  match req:
    case Bad{why}:
      ""
    case Request{method, target, headers, body}:
      method

# request body against Content-Length
def ask.short(
  method: String,
  target: String,
  headers: List<&2, Header>,
  n: Nat,
  body: String,
  short: Bool
) -> Request:
  match short:
    case True{}:
      Bad{"the request body stopped before its Content-Length"}
    case False{}:
      Request{method, target, headers, octs.take(body, n)}

# a request body framed by Content-Length (RFC 9110 §8.6 / RFC 9112 §6.3)
def ask.clen(
  method: String,
  target: String,
  headers: List<&2, Header>,
  +n: Nat,
  +body: String
) -> Request:
  ask.short(method, target, headers, n, body, Nat.is_lt(octs.len(body), n))

# Content-Length when it reads as a number, bad when it does not; a request
# with none has no body, whatever follows it (RFC 9112 §6.3 items 5, 7)
def ask.len(
  method: String,
  target: String,
  headers: List<&2, Header>,
  l: Length,
  body: String
) -> Request:
  match l:
    case NoLength{}:
      Request{method, target, headers, ""}
    case Length{n}:
      ask.clen(method, target, headers, n, body)
    case BadLength{}:
      Bad{clen.bad()}

# a chunked request body, or why the chunk framing was rejected
def ask.chunked(
  method: String,
  target: String,
  headers: List<&2, Header>,
  body: String,
  bad: Maybe<&2, String>
) -> Request:
  match bad:
    case None{}:
      Request{method, target, headers, dechunk(body)}
    case Some{why}:
      Bad{why}

# scan chunk sizes, then decode when they are hex and closed by 0
def ask.chunks(
  method: String,
  target: String,
  headers: List<&2, Header>,
  +body: String
) -> Request:
  ask.chunked(method, target, headers, body,
    chunks.scan(String.length(body), divide(body, "\r\n")))

# Transfer-Encoding together with Content-Length is a bad request
def ask.te.clash(
  method: String,
  target: String,
  headers: List<&2, Header>,
  body: String,
  present: Bool
) -> Request:
  match present:
    case True{}:
      Bad{"Content-Length and Transfer-Encoding conflict"}
    case False{}:
      ask.chunks(method, target, headers, body)

# chunked framing, or Content-Length, or no body; a last coding other than
# chunked does not say where the body ends (RFC 9112 §6.3 item 4)
def ask.te(
  method: String,
  target: String,
  headers: List<&2, Header>,
  te: Coding,
  +lens: List<&2, String>,
  body: String
) -> Request:
  match te:
    case NoCoding{}:
      ask.len(method, target, headers, clen.read(lens), body)
    case ByChunks{}:
      ask.te.clash(method, target, headers, body, clen.any(lens))
    case OtherCoding{}:
      Bad{"Transfer-Encoding is not chunked"}

# disagreeing Content-Length values are bad before framing
def ask.agree(
  method: String,
  target: String,
  headers: List<&2, Header>,
  te: Coding,
  +lens: List<&2, String>,
  body: String,
  ok: Bool
) -> Request:
  match ok:
    case False{}:
      Bad{"Content-Length values disagree"}
    case True{}:
      ask.te(method, target, headers, te, lens, body)

# the headers that decide request framing (RFC 9112 §6.3)
def ask.frame(
  method: String,
  target: String,
  headers: List<&2, Header>,
  te: Coding,
  +lens: List<&2, String>,
  body: String
) -> Request:
  ask.agree(method, target, headers, te, lens, body, clen.agree(lens))

# the request of a target that is one
def ask.aimed(
  method: String,
  aimed: Aimed,
  +ls: List<&2, String>,
  body: String
) -> Request:
  Aimed{target, headers} = aimed
  ask.frame(method, target, headers, head.coding(ls),
    head.values(ls, "content-length"), body)

# the request, or a bad one when the target is of no form that is taken
def ask.origin(
  +method: String,
  +target: String,
  +ls: List<&2, String>,
  body: String,
  ok: Bool
) -> Request:
  match ok:
    case False{}:
      Bad{"the request-target is not in origin-form"}
    case True{}:
      ask.aimed(method, target.taken(target.origin(target), method, target,
        head.list(ls)), ls, body)

# request-line: method SP request-target SP HTTP-version (RFC 9112 §3)
def ask.line(
  +method: String,
  +target: String,
  +ls: List<&2, String>,
  body: String
) -> Request:
  ask.origin(method, target, ls, body,
    target.form(method, target, target.origin(target)))

# three fields of the request-line, or torn
def ask.parts(
  ps: List<&2, String>,
  +ls: List<&2, String>,
  body: String
) -> Request:
  match ps:
    case []:
      Bad{"the request has no request line"}
    case m <> rest:
      match rest:
        case []:
          Bad{"the request line has no target"}
        case t <> _ver:
          ask.line(m, t, ls, body)

# --- whether a header line has a name (laws/HeaderLinesHaveNames.bend) ---

# one character of a header line: one that a name may hold goes on, and any
# other has to be the colon after a name; `some` says whether there is one
def name.walk.step(
  ok: Bool,
  colon: Bool,
  some: Bool,
  rest: Unit -> Bool
) -> Bool:
  match ok:
    case True{}:
      rest(Unit{})
    case False{}:
      Bool.and(colon, some)

# whether the rest of a header line is that of a name, a colon and a value
def name.walk(line: String, some: Bool) -> Bool:
  match line:
    case SNil{}:
      False{}
    case SCon{Chr{+cp}, t}:
      name.walk.step(Safe.tchar.quick(cp), U32.is_eq(cp, 58), some,
        _u => name.walk(t, True{}))

# whether a header line is a token, which a name is, and a colon right after it
# (RFC 9110 §5.1, RFC 9112 §5)
def line.named(line: String) -> Bool:
  name.walk(line, False{})

# whether any header line is not
def head.unnamed(ls: List<&2, String>) -> Bool:
  match ls:
    case []:
      False{}
    case h <> t:
      Bool.or(Bool.not(line.named(h)), head.unnamed(t))

# name.walk with no closure for a character: `more` says whether the walk goes
# on, `ok` what it found if it does not (laws/HeadWalkedAsSpecified.bend)
def name.walk.go(s: String, some: Bool, more: Bool, ok: Bool) -> Bool:
  match s more:
    case _ False{}:
      ok
    case SNil{} True{}:
      False{}
    case SCon{Chr{+cp}, t} True{}:
      name.walk.go(t, True{}, Safe.tchar.quick(cp),
        Bool.and(U32.is_eq(cp, 58), some))

# line.named, sooner
def line.named.quick(line: String) -> Bool:
  name.walk.go(line, False{}, True{}, False{})

# head.unnamed, by line.named.quick
def head.unnamed.quick(ls: List<&2, String>) -> Bool:
  match ls:
    case []:
      False{}
    case h <> t:
      Bool.or(Bool.not(line.named.quick(h)), head.unnamed.quick(t))

# --- what a request's head is refused for (laws/RequestLinesNotMisread.bend,
# laws/RequestNamesItsHost.bend, laws/RequestBodyNeverGuessed.bend) ---

# a search that is over, or goes on
def search.step(found: Bool, rest: Unit -> Bool) -> Bool:
  match found:
    case True{}:
      True{}
    case False{}:
      rest(Unit{})

# whether a head holds a CR that no LF comes after, or a NUL; `cr` says
# whether the character before this text is a CR. A head is cut before the CR
# LF CR LF that ends it, so a CR it ends with is followed by another CR.
def head.stray(s: String, cr: Bool) -> Bool:
  match s:
    case SNil{}:
      cr
    case SCon{+h, t}:
      search.step(Bool.or(Char.is_eq(h, Chr{0}),
        Bool.and(cr, Bool.not(Char.is_eq(h, '\n')))),
        _u => head.stray(t, Char.is_eq(h, '\r')))

# whether a line of a head starts with a space or a tab; `first` says whether
# this text starts a line
def head.folded(s: String, first: Bool) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{+h, t}:
      search.step(Bool.and(first, blank(h)),
        _u => head.folded(t, Char.is_eq(h, '\n')))

# head.stray walking the codes, with no closure and no Char made for a
# character; `found` says whether one has been seen
# (laws/HeadWalkedAsSpecified.bend)
def head.stray.go(s: String, cr: Bool, found: Bool) -> Bool:
  match s found:
    case _ True{}:
      True{}
    case SNil{} False{}:
      cr
    case SCon{Chr{+c}, t} False{}:
      head.stray.go(t, U32.is_eq(c, 13),
        Bool.or(U32.is_eq(c, 0), Bool.and(cr, U32.is_ne(c, 10))))

# head.stray, sooner
def head.stray.quick(s: String, cr: Bool) -> Bool:
  head.stray.go(s, cr, False{})

# head.folded walked the same way
def head.folded.go(s: String, first: Bool, found: Bool) -> Bool:
  match s found:
    case _ True{}:
      True{}
    case SNil{} False{}:
      False{}
    case SCon{Chr{+c}, t} False{}:
      head.folded.go(t, U32.is_eq(c, 10),
        Bool.and(first, Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9))))

# head.folded, sooner
def head.folded.quick(s: String, first: Bool) -> Bool:
  head.folded.go(s, first, False{})

# the third of a request line's words
def third(ps: List<&2, String>) -> String:
  match ps:
    case []:
      ""
    case _h <> t:
      second(t)

# the HTTP-version a request line names, without the CR that ends the line
def version.of(start: String) -> String:
  first(String.split(third(String.split(start, ' ')), '\r'))

# what a character of a Host value is: one a name may hold, the `%` two hex
# digits follow, the `:` a port follows, or none of these
type HostChar is Data:
  Plain{}
  Percent{}
  Colon{}
  Alien{}

# the characters a host's name is made of, but for `%` and its digits:
# unreserved and sub-delims (RFC 3986 §2.2, §2.3, §3.2.2)
def host.plain() -> String:
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._~!$&'()*+,;="

# a character by whether it is a `%`, a `:` or one a name may hold
def host.char.of(percent: Bool, colon: Bool, plain: Bool) -> HostChar:
  match percent colon plain:
    case True{} _ _:
      Percent{}
    case False{} True{} _:
      Colon{}
    case False{} False{} True{}:
      Plain{}
    case False{} False{} False{}:
      Alien{}

# whether a code of 126 or under is one of host.plain's: the ranges and single
# codes of those characters, the common ones first
def host.plain.of(+c: U32) -> Bool:
  Bool.or(Bool.and(U32.is_ge(c, 97), U32.is_le(c, 122)),
    Bool.or(Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57)),
    Bool.or(U32.is_eq(c, 46),
    Bool.or(U32.is_eq(c, 45),
    Bool.or(Bool.and(U32.is_ge(c, 65), U32.is_le(c, 90)),
    Bool.or(Bool.and(U32.is_ge(c, 38), U32.is_le(c, 44)),
    Bool.or(U32.is_eq(c, 95),
    Bool.or(U32.is_eq(c, 126),
    Bool.or(U32.is_eq(c, 33),
    Bool.or(U32.is_eq(c, 36),
    Bool.or(U32.is_eq(c, 59), U32.is_eq(c, 61))))))))))))

# whether a code is one of host.plain's; none over 126, the highest of them
def host.plain.code(+c: U32) -> Bool:
  Bool.and(U32.is_le(c, 126), host.plain.of(c))

# whether host.plain holds a character, by its code and with no walk of the
# text (laws/RequestNamesItsHost.bend)
def host.plain.has(c: Char) -> Bool:
  match c:
    case Chr{x}:
      host.plain.code(x)

# what a character of a Host value is
def host.char(+c: Char) -> HostChar:
  host.char.of(Char.is_eq(c, '%'), Char.is_eq(c, ':'),
    host.plain.has(c))

# whether a text is digits, or empty: what may follow a host's `:`
def host.digits(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{h, t}:
      Safe.all.step(Url.holds("0123456789", h), _u => host.digits(t))

# one character of a name: `rest` reads on, given how many hex digits have to
# come first, and `port` reads what follows as a port
def host.name.step(c: HostChar, rest: Nat -> Bool, port: Unit -> Bool) -> Bool:
  match c:
    case Plain{}:
      rest(0n)
    case Percent{}:
      rest(2n)
    case Colon{}:
      port(Unit{})
    case Alien{}:
      False{}

# whether a text is a name and a port after a `:`, if there is one; `hex` is
# how many hex digits a `%` before this text still needs
def host.name(s: String, hex: Nat) -> Bool:
  match s hex:
    case SNil{} 0n:
      True{}
    case SNil{} 1n+_k:
      False{}
    case SCon{h, t} 1n+k:
      Safe.all.step(Url.holds("0123456789abcdefABCDEF", h),
        _u => host.name(t, k))
    case SCon{+h, +t} 0n:
      host.name.step(host.char(h), n => host.name(t, n), _u => host.digits(t))

# whether what follows an address in brackets is nothing, or a port
def host.port(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{h, t}:
      Safe.all.step(Char.is_eq(h, ':'), _u => host.digits(t))

# one character of an address in brackets: its `]`, after which `port` reads a
# port, one an address may hold, or neither
def host.six.step(
  end: Bool,
  ok: Bool,
  port: Unit -> Bool,
  rest: Unit -> Bool
) -> Bool:
  match end ok:
    case True{} _:
      port(Unit{})
    case False{} True{}:
      rest(Unit{})
    case False{} False{}:
      False{}

# whether a text is the rest of an address in brackets, its `]`, and a port if
# there is one; `colon` says whether the address has had a `:`. Which such
# texts are addresses is not looked into.
def host.six(s: String, +colon: Bool) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{+h, +t}:
      host.six.step(Char.is_eq(h, ']'), Url.v6.char(h),
        _u => Bool.and(colon, host.port(t)),
        _v => host.six(t, Bool.or(colon, Char.is_eq(h, ':'))))

# a Host value once it is known whether it opens with a `[`
def host.ok.at(six: Bool, h: Char, t: String) -> Bool:
  match six:
    case True{}:
      host.six(t, False{})
    case False{}:
      host.name(SCon{h, t}, 0n)

# whether a Host value is one: empty, or a host and its port, if it has one
# (RFC 9110 §7.2)
def host.ok(value: String) -> Bool:
  match value:
    case SNil{}:
      True{}
    case SCon{+h, t}:
      host.ok.at(Char.is_eq(h, '['), h, t)

# a reason a head is refused, when it is
def fault.when(bad: Bool, why: String) -> Maybe<&2, String>:
  match bad:
    case True{}:
      Some{why}
    case False{}:
      None{}

# the first reason there is
def fault.or(m: Maybe<&2, String>, rest: Unit -> Maybe<&2, String>) -> Maybe<&2, String>:
  match m:
    case Some{why}:
      Some{why}
    case None{}:
      rest(Unit{})

# what is wrong with a request's Host fields, given their values (RFC 9112
# §3.2: a server must answer 400): an HTTP/1.1 request has none, there is more
# than one, or the one there is names no host
def host.fault(+version: String, hosts: List<&2, String>) -> Maybe<&2, String>:
  match hosts:
    case []:
      fault.when(String.eq(version, "HTTP/1.1"), "the request has no Host")
    case v <> t:
      match t:
        case []:
          fault.when(Bool.not(host.ok(v)), "the Host is not a valid host and port")
        case _w <> _r:
          Some{"the request has more than one Host"}

# whether what comes after `HTTP/1.` is one digit
def version.minor(rest: String) -> Bool:
  match rest:
    case SCon{+c, SNil{}}:
      Char.is_digit(c)
    case _:
      False{}

# whether this is a version whose requests are read here: HTTP/1 and any minor
# version (RFC 9112 §2.3)
def version.ok(+v: String) -> Bool:
  Safe.all.step(String.starts_with(v, "HTTP/1."),
    _u => version.minor(String.drop(v, 7n)))

# whether a method is a token (RFC 9110 §9.1, §5.6.2). A token has a character,
# which the walk alone would not ask.
def method.ok(method: String) -> Bool:
  match method:
    case SNil{}:
      False{}
    case SCon{c, cs}:
      Safe.tchars(SCon{c, cs})

# whether these are the words of a request line, the CR of its end on the last
# and the method a token (laws/MethodIsAToken.bend)
def line.words(ws: List<&2, String>) -> Bool:
  match ws:
    case Con{method, Con{_target, Con{version, Nil{}}}}:
      Bool.and(version.ok(first(String.split(version, '\r'))),
        method.ok(method))
    case _:
      False{}

# whether a line is a method, a target and a version, one space between them
# (laws/RequestLineIsThreeWords.bend)
def line.ok(start: String) -> Bool:
  line.words(String.split(start, ' '))

# how many codings a comma list has; empty items are none (RFC 9110 §5.6.1.2)
def coding.items(items: List<&2, String>) -> Nat:
  match items:
    case []:
      0n
    case h <> t:
      Nat.add(Bool.pick(Nat, String.is_empty(blanks.trim(h)), 0n, 1n),
        coding.items(t))

# how many the values of the Transfer-Encoding fields have, which are one list
def coding.count(vs: List<&2, String>) -> Nat:
  match vs:
    case []:
      0n
    case v <> t:
      Nat.add(coding.items(String.split(v, ',')), coding.count(t))

# whether there is a Transfer-Encoding
def coding.any(te: Coding) -> Bool:
  match te:
    case NoCoding{}:
      False{}
    case ByChunks{}:
      True{}
    case OtherCoding{}:
      True{}

# what is wrong with a Transfer-Encoding, given a head's fields: HTTP/1.0 has
# none, so whatever passed such a request on may have framed it otherwise (RFC
# 9112 §6.1: the framing is faulty)
def coding.fault(old: Bool, ls: List<&2, String>) -> Maybe<&2, String>:
  match old:
    case False{}:
      None{}
    case True{}:
      fault.when(coding.any(head.coding(ls)),
        "an HTTP/1.0 request has a Transfer-Encoding")

# what else is wrong with a head, given the words of its first line: that they
# are no request line, or a body that would reach
# the handler with a coding still on it, as only chunks are taken off here
# (RFC 9112 §6.1)
def head.fault.more(
  words: List<&2, String>,
  +version: String,
  +ls: List<&2, String>
) -> Maybe<&2, String>:
  fault.or(coding.fault(String.eq(version, "HTTP/1.0"), ls),
    _u => fault.or(fault.when(Bool.not(line.words(words)),
      "the request line is not a method, a target and an HTTP/1 version"),
      _v => fault.when(Nat.is_lt(1n,
        coding.count(head.values(ls, "transfer-encoding"))),
        "Transfer-Encoding has a coding beside chunked")))

# what is wrong with a head, given its lines. A line that is no name and colon,
# such as one with whitespace between them (RFC 9112 §5.1: a server must answer
# 400), names no field here, so a Content-Length or Transfer-Encoding in it would
# go unread, and whatever passed the request on may have read it.
def head.fault.lines(ls: List<&2, String>) -> Maybe<&2, String>:
  match ls:
    case []:
      None{}
    case start <> +t:
      +words = String.split(start, ' ')
      +version = first(String.split(third(words), '\r'))
      fault.or(fault.when(head.unnamed(t),
        "a header line is not a name, a colon and a value"),
        _u => fault.or(host.fault(version, head.values(t, "host")),
          _v => head.fault.more(words, version, t)))

# why a request is refused for its head alone, if it is, given the head's
# lines too. A CR alone or a NUL
# must not be passed on (RFC 9112 §2.2, RFC 9110 §5.5), nor a line that starts
# with whitespace: it goes on the field before it for one reader and is a field
# for another (RFC 9112 §2.2, §5.2).
def head.fault.of(+before: String, ls: List<&2, String>) -> Maybe<&2, String>:
  fault.or(fault.when(head.stray(before, False{}),
    "the request head has a CR without an LF, or a NUL"),
    _u => fault.or(fault.when(head.folded(before, False{}),
      "a header line starts with whitespace"),
      _v => head.fault.lines(ls)))

# head.fault.lines, by head.unnamed.quick
def head.fault.lines.quick(ls: List<&2, String>) -> Maybe<&2, String>:
  match ls:
    case []:
      None{}
    case start <> +t:
      +words = String.split(start, ' ')
      +version = first(String.split(third(words), '\r'))
      fault.or(fault.when(head.unnamed.quick(t),
        "a header line is not a name, a colon and a value"),
        _u => fault.or(host.fault(version, head.values(t, "host")),
          _v => head.fault.more(words, version, t)))

# head.fault.of with the quick walks, which a server uses
# (laws/HeadWalkedAsSpecified.bend)
def head.fault.quick(+before: String, ls: List<&2, String>) -> Maybe<&2, String>:
  fault.or(fault.when(head.stray.quick(before, False{}),
    "the request head has a CR without an LF, or a NUL"),
    _u => fault.or(fault.when(head.folded.quick(before, False{}),
      "a header line starts with whitespace"),
      _v => head.fault.lines.quick(ls)))

# why a request is refused for its head alone, if it is
def head.fault(+before: String) -> Maybe<&2, String>:
  head.fault.of(before, String.lines(before))

# the head's lines, with the request-line read off the first
def ask.head(+ls: List<&2, String>, body: String) -> Request:
  match ls:
    case []:
      Bad{"the request has no request line"}
    case +h <> t:
      ask.parts(String.split(h, ' '), t, body)

# a head's lines, once it is known whether the request is refused for them
def ask.sound(
  fault: Maybe<&2, String>,
  +ls: List<&2, String>,
  body: String
) -> Request:
  match fault:
    case Some{why}:
      Bad{why}
    case None{}:
      ask.head(ls, body)

# a request's head, its lines and what follows it
def ask.lined(before: String, +ls: List<&2, String>, body: String) -> Request:
  ask.sound(head.fault.of(before, ls), ls, body)

# a head without the CRLF it starts with, once it is known whether it does
def head.open.step(blank: Bool, +before: String) -> String:
  match blank:
    case True{}:
      String.drop(before, 2n)
    case False{}:
      before

# a head without the CRLF it starts with: some clients send one after a body,
# where the next request starts (RFC 9112 §2.2)
def head.open(+before: String) -> String:
  head.open.step(String.starts_with(before, "\r\n"), before)

# a request's text divided into its head and what is after it, without a blank
# line before it (laws/BlankLineBeforeRequest.bend)
def ask.open(c: Cut) -> Cut:
  match c:
    case NoCut{}:
      NoCut{}
    case Cut{+before, after}:
      Cut{head.open(before), after}

# a request divided into its head and everything after the blank line
def ask.cut(c: Cut) -> Request:
  match c:
    case NoCut{}:
      Bad{"the request head has no blank line after it"}
    case Cut{+before, after}:
      ask.lined(before, String.lines(before), after)

# the method, target, headers, and body of a raw request
def ask(raw: String) -> Request:
  ask.cut(ask.open(divide(raw, "\r\n\r\n")))

# a parsed request on one line, for a test to read
def ask.show(r: Request) -> String:
  match r:
    case Bad{why}:
      "bad " ++ why
    case Request{method, target, headers, body}:
      method ++ " " ++ target ++ " " ++ body

# --- when a response has all arrived (RFC 9112 §6.3) ---

# 204 and 304 carry no body; a status line that did not parse is framed by
# its headers
def status.bare(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{n}:
      status.nocontent(n)

# a 1xx status is an interim response (RFC 9110 §15.2); a status line that
# did not parse is not
def status.interim(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+n}:
      Bool.and(U32.is_le(100, n), U32.is_lt(n, 200))

# a Content-Length that reads as a number, or the close when there is none;
# with one that does not read the response is torn, so nothing more is needed
def frame.sized(l: Length) -> Frame:
  match l:
    case NoLength{}:
      Closed{}
    case Length{n}:
      Sized{n}
    case BadLength{}:
      Bare{}

# Content-Length values that agree frame the body; with any others the
# response is torn, so nothing more is needed
def frame.agree(+lens: List<&2, String>, ok: Bool) -> Frame:
  match ok:
    case False{}:
      Bare{}
    case True{}:
      frame.sized(clen.read(lens))

# some other coding runs to the close; beside a Content-Length the response
# is torn, so nothing more is needed
def frame.other(present: Bool) -> Frame:
  match present:
    case True{}:
      Bare{}
    case False{}:
      Closed{}

# the last coding wins over Content-Length (RFC 9112 §6.3 item 4)
def frame.te(te: Coding, +lens: List<&2, String>) -> Frame:
  match te:
    case NoCoding{}:
      frame.agree(lens, clen.agree(lens))
    case ByChunks{}:
      Chunked{}
    case OtherCoding{}:
      frame.other(clen.any(lens))

# the framing of a response: none when bare (a reply to HEAD, a 204 or a 304)
# or refused for its Content-Length, else by its last transfer coding, else
# Content-Length, else the close
def frame(bare: Bool, te: Coding, +lens: List<&2, String>) -> Frame:
  match bare:
    case True{}:
      Bare{}
    case False{}:
      frame.te(te, lens)

# a zero chunk's trailer section has ended: at once, or after its fields
def chunks.trailer(+after: String) -> Bool:
  Bool.or(String.starts_with(after, "\r\n"), String.contains(after, "\r\n\r\n"))

# a chunk that has all arrived: on to the next chunk header, else not yet
def chunks.ended.data(
  +after: String,
  +n: Nat,
  ready: Bool,
  rest: Cut -> Bool
) -> Bool:
  match ready:
    case False{}:
      False{}
    case True{}:
      rest(divide(octs.drop(after, Nat.add(n, 2n)), "\r\n"))

# a chunk of size n: the last one when n is 0
def chunks.ended.size(
  +after: String,
  +n: Nat,
  zero: Bool,
  rest: Cut -> Bool
) -> Bool:
  match zero:
    case True{}:
      chunks.trailer(after)
    case False{}:
      chunks.ended.data(after, n, chunks.ready(after, n), rest)

# a chunk header: a size that is not hex ends the read (the parse rejects it)
def chunks.ended.hex(
  +before: String,
  +after: String,
  ok: Bool,
  rest: Cut -> Bool
) -> Bool:
  match ok:
    case False{}:
      True{}
    case True{}:
      +n = hexlen(before)
      chunks.ended.size(after, n, Nat.is_eq(n, 0n), rest)

# a chunk header that has arrived, or not yet
def chunks.ended.at(c: Cut, rest: Cut -> Bool) -> Bool:
  match c:
    case NoCut{}:
      False{}
    case Cut{+before, +after}:
      chunks.ended.hex(before, after, hex.well(chunks.token(before)), rest)

# whether a chunked body has reached the end of its last chunk
def chunks.ended(fuel: Nat, c: Cut) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+f:
      chunks.ended.at(c, cut => chunks.ended(f, cut))

# whether a body has all arrived under its framing
def whole.of(f: Frame, +body: String) -> Bool:
  match f:
    case Bare{}:
      True{}
    case Sized{n}:
      Nat.is_ge(octs.len(body), n)
    case Chunked{}:
      chunks.ended(String.length(body), divide(body, "\r\n"))
    case Closed{}:
      False{}

# a head that is interim: whole when what follows is; else whole under the
# framing it gives
def whole.step(
  asked: Bool,
  +ls: List<&2, String>,
  +after: String,
  interim: Bool,
  rest: Cut -> Bool
) -> Bool:
  match interim:
    case True{}:
      rest(divide(after, "\r\n\r\n"))
    case False{}:
      whole.of(frame(Bool.or(asked, status.bare(status.of(ls))),
        head.coding(head.rest(ls)),
        head.values(head.rest(ls), "content-length")),
        after)

# a response whose head has ended, or not yet
def whole.at(asked: Bool, c: Cut, rest: Cut -> Bool) -> Bool:
  match c:
    case NoCut{}:
      False{}
    case Cut{before, after}:
      +ls = head.lines(before)
      whole.step(asked, ls, after, status.interim(status.of(ls)), rest)

# the heads in turn, at most `fuel` of them
def whole.go(fuel: Nat, +asked: Bool, c: Cut) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+f:
      whole.at(asked, c, cut => whole.go(f, asked, cut))

# whether the text received so far is a whole response to a request with
# this method (RFC 9112 §6.3), interim 1xx heads read past (RFC 9110 §15.2);
# a response framed by the close never is
def whole(+method: String, +raw: String) -> Bool:
  whole.go(String.length(raw), String.eq(method, "HEAD"),
    divide(raw, "\r\n\r\n"))

# --- a response read by the request's method (RFC 9110 §15.2, §6.4.1) ---

# a 1xx, 204 or 304 response has no body (RFC 9110 §6.4.1)
def status.empty(+m: Maybe<&2, U32>) -> Bool:
  Bool.or(status.interim(m), status.bare(m))

# a head that has no body: its status and fields (RFC 9110 §6.4.1)
def head.bare(m: Maybe<&2, U32>, ls: List<&2, String>) -> Plan:
  match m:
    case None{}:
      Unplanned{"the response has no status line"}
    case Some{n}:
      Planned{n, head.list(ls), Bare{}}

# a final head's plan once it is known whether it has a body
def head.final.of(
  bare: Bool,
  +m: Maybe<&2, U32>,
  +ls: List<&2, String>
) -> Plan:
  match bare:
    case True{}:
      head.bare(m, ls)
    case False{}:
      head.plan(m, ls)

# a final head's plan: no body for a reply to HEAD or a 1xx, 204 or 304 status
# (RFC 9110 §6.4.1, §9.3.2), else as head.plan frames it
def head.final(asked: Bool, +ls: List<&2, String>) -> Plan:
  +m = status.of(ls)
  head.final.of(Bool.or(asked, status.empty(m)), m, head.rest(ls))

# an interim head is skipped when anything follows it
def interim.skip.of(m: Maybe<&2, U32>, more: Bool) -> Bool:
  Bool.and(status.interim(m), more)

# an interim head is skipped when more text follows it
def interim.skip(m: Maybe<&2, U32>, after: String) -> Bool:
  interim.skip.of(m, Bool.not(String.is_empty(after)))

# the final head with no body: its status and fields, an empty body
def parse.to.bare(m: Maybe<&2, U32>, ls: List<&2, String>) -> Reply:
  match m:
    case None{}:
      Torn{"the response has no status line"}
    case Some{n}:
      Reply{n, head.list(ls), ""}

# the final head: with no body, or framed as parse frames it
def parse.to.final(
  m: Maybe<&2, U32>,
  +ls: List<&2, String>,
  after: String,
  bare: Bool
) -> Reply:
  match bare:
    case True{}:
      parse.to.bare(m, ls)
    case False{}:
      parse.status(m, ls, after)

# an interim head is skipped, any other is the final one
def parse.to.step(
  head: Bool,
  +ls: List<&2, String>,
  +m: Maybe<&2, U32>,
  +after: String,
  skip: Bool,
  rest: Cut -> Reply
) -> Reply:
  match skip:
    case True{}:
      rest(divide(after, "\r\n\r\n"))
    case False{}:
      parse.to.final(m, head.rest(ls), after,
        Bool.or(head, status.empty(m)))

# a head that has ended, or the reason it has not
def parse.to.at(head: Bool, c: Cut, rest: Cut -> Reply) -> Reply:
  match c:
    case NoCut{}:
      Torn{"the response head has no blank line after it"}
    case Cut{before, +after}:
      +ls = head.lines(before)
      +m = status.of(ls)
      parse.to.step(head, ls, m, after, interim.skip(m, after), rest)

# the heads in turn, at most `fuel` of them
def parse.to.go(fuel: Nat, +head: Bool, c: Cut) -> Reply:
  match fuel:
    case 0n:
      Torn{"the response head has no blank line after it"}
    case 1n+f:
      parse.to.at(head, c, cut => parse.to.go(f, head, cut))

# the response to a request with this method (RFC 9112 §6.3): interim 1xx
# heads skipped, and no body for HEAD or a 1xx, 204 or 304 final status
def parse.to(+method: String, +raw: String) -> Reply:
  parse.to.go(String.length(raw), String.eq(method, "HEAD"),
    divide(raw, "\r\n\r\n"))

# --- when a response has all arrived, judged read by read ---
# laws/ReadStateMatchesWholeText.bend
#
# The client judges the text it has received after every read. Judging the
# whole text each time (whole) costs the whole text each time; the state
# below carries the judgement from one read to the next, so a read costs what
# it brought (and the head, while no final head has ended). hear.more(
# hear.of(method, a), b) is hear.of(method, a ++ b), and hear.done of it is
# whole(method, a ++ b).

# bytes of UTF-8 walked off the front of a string: all of it, with this many
# still owed, or a stop at the first character that does not fit in what was
# left, with what was left and the text from that character on
type Skip is Data:
  Short{owed: Nat}
  Over{left: Nat, rest: String}

# one step of the skip: a character wider than what is left stops it
def octs.skip.step(
  short: Bool,
  +n: Nat,
  h: Char,
  t: String,
  rest: Unit -> Skip
) -> Skip:
  match short:
    case True{}:
      Over{n, SCon{h, t}}
    case False{}:
      rest(Unit{})

# walk n bytes of UTF-8 off a string, as octs.drop does, saying how it ended
def octs.skip(s: String, +n: Nat) -> Skip:
  match s:
    case SNil{}:
      Short{n}
    case SCon{+h, +t}:
      +w = octs.width(Char.to_u32(h))
      octs.skip.step(Nat.is_lt(n, w), n, h, t, _u => octs.skip(t, Nat.sub(n, w)))

# where a chunked body's walk stands: ended; waiting at a chunk header (or the
# last chunk's trailer) that has not all arrived; inside a chunk's data with
# octets still owed; or at the end of a chunk's data, at what should be its
# CRLF. `fuel` is what chunks.ended would have left there.
type Walk is Data:
  Ended{}
  Hold{fuel: Nat, rest: String}
  Owed{fuel: Nat, owed: Nat}
  Tail{fuel: Nat, left: Nat, rest: String}

# a chunk's data skipped: whether its CRLF has arrived, and on to the next
# chunk header when it has
def walk.crlf(
  g: Nat,
  +left: Nat,
  +rest: String,
  ready: Bool,
  go: String -> Walk
) -> Walk:
  match ready:
    case True{}:
      go(octs.drop(rest, Nat.add(left, 2n)))
    case False{}:
      Tail{g, left, rest}

# a chunk's data: all of what arrived, with octets still owed, or its end
def walk.data(+g: Nat, s: Skip, go: String -> Walk) -> Walk:
  match s:
    case Short{owed}:
      Owed{g, owed}
    case Over{+left, +rest}:
      walk.crlf(g, left, rest, Bool.and(octs.has(rest, Nat.add(left, 2n)),
        String.starts_with(rest, "\r\n")), go)

# the last chunk: ended once its trailer section has
def walk.trail(g: Nat, rest: String, ended: Bool) -> Walk:
  match ended:
    case True{}:
      Ended{}
    case False{}:
      Hold{1n+g, rest}

# a chunk of size n: the last one when n is 0
def walk.size(
  +g: Nat,
  rest: String,
  +after: String,
  +n: Nat,
  zero: Bool,
  go: String -> Walk
) -> Walk:
  match zero:
    case True{}:
      walk.trail(g, rest, chunks.trailer(after))
    case False{}:
      walk.data(g, octs.skip(after, n), go)

# a chunk header: a size that is not hex ends the walk (the parse rejects it)
def walk.hex(
  +g: Nat,
  rest: String,
  +before: String,
  +after: String,
  ok: Bool,
  go: String -> Walk
) -> Walk:
  match ok:
    case False{}:
      Ended{}
    case True{}:
      +n = hexlen(before)
      walk.size(g, rest, after, n, Nat.is_eq(n, 0n), go)

# a chunk header that has arrived, or not yet
def walk.at(+g: Nat, rest: String, c: Cut, go: String -> Walk) -> Walk:
  match c:
    case NoCut{}:
      Hold{1n+g, rest}
    case Cut{+before, +after}:
      walk.hex(g, rest, before, after, hex.well(chunks.token(before)), go)

# the walk of chunks.ended from the chunk header at the front of a text
def walk(fuel: Nat, +rest: String) -> Walk:
  match fuel:
    case 0n:
      Hold{0n, rest}
    case 1n+f:
      +g = f
      walk.at(g, rest, divide(rest, "\r\n"), s => walk(g, s))

# whether the walk has ended
def walk.done(w: Walk) -> Bool:
  match w:
    case Ended{}:
      True{}
    case Hold{fuel, rest}:
      False{}
    case Owed{fuel, owed}:
      False{}
    case Tail{fuel, left, rest}:
      False{}

# the walk once m more characters, b, have arrived
def walk.more(w: Walk, +m: Nat, b: String) -> Walk:
  match w:
    case Ended{}:
      Ended{}
    case Hold{fuel, rest}:
      walk(Nat.add(fuel, m), rest ++ b)
    case Owed{g, owed}:
      +f = Nat.add(g, m)
      walk.data(f, octs.skip(b, owed), s => walk(f, s))
    case Tail{g, left, rest}:
      +f = Nat.add(g, m)
      walk.data(f, Over{left, rest ++ b}, s => walk(f, s))

# where a response stands: no final head yet (with the text from the head
# being read on, and the fuel whole.go would have there); no body, so whole;
# framed by the close, so never whole; sized, with the octets that have
# arrived; or chunked, with its walk
type Hear is Data:
  Heads{fuel: Nat, asked: Bool, raw: String}
  Whole{}
  Never{}
  Count{n: Nat, have: Nat}
  Walking{w: Walk}

# a final head's body under its framing
def hear.body(f: Frame, +after: String) -> Hear:
  match f:
    case Bare{}:
      Whole{}
    case Sized{n}:
      Count{n, octs.len(after)}
    case Chunked{}:
      Walking{walk(String.length(after), after)}
    case Closed{}:
      Never{}

# an interim head: on to the next; a final one: its body
def hear.step(
  asked: Bool,
  +ls: List<&2, String>,
  +after: String,
  interim: Bool,
  go: String -> Hear
) -> Hear:
  match interim:
    case True{}:
      go(after)
    case False{}:
      hear.body(frame(Bool.or(asked, status.bare(status.of(ls))),
        head.coding(head.rest(ls)),
        head.values(head.rest(ls), "content-length")),
        after)

# a head that has ended, or not yet
def hear.at(
  +g: Nat,
  +asked: Bool,
  raw: String,
  c: Cut,
  go: String -> Hear
) -> Hear:
  match c:
    case NoCut{}:
      Heads{1n+g, asked, raw}
    case Cut{before, after}:
      +ls = head.lines(before)
      hear.step(asked, ls, after, status.interim(status.of(ls)), go)

# the heads in turn, as whole.go reads them
def hear.go(fuel: Nat, +asked: Bool, +raw: String) -> Hear:
  match fuel:
    case 0n:
      Heads{0n, asked, raw}
    case 1n+f:
      +g = f
      hear.at(g, asked, raw, divide(raw, "\r\n\r\n"), s => hear.go(g, asked, s))

# where a response to a request with this method stands, read from the
# whole text received so far
def hear.of(+method: String, +raw: String) -> Hear:
  hear.go(String.length(raw), String.eq(method, "HEAD"), raw)

# whether the response has all arrived
def hear.done(h: Hear) -> Bool:
  match h:
    case Heads{fuel, asked, raw}:
      False{}
    case Whole{}:
      True{}
    case Never{}:
      False{}
    case Count{n, have}:
      Nat.is_ge(have, n)
    case Walking{w}:
      walk.done(w)

# where a response stands once more text, b, has arrived
def hear.more(h: Hear, +b: String) -> Hear:
  match h:
    case Heads{fuel, asked, raw}:
      hear.go(Nat.add(fuel, String.length(b)), asked, raw ++ b)
    case Whole{}:
      Whole{}
    case Never{}:
      Never{}
    case Count{n, have}:
      Count{n, Nat.add(have, octs.len(b))}
    case Walking{w}:
      Walking{walk.more(w, String.length(b), b)}

# whether a walk can be advanced by a count of octets alone: inside a chunk's
# data that still owes at least that many
def walk.counts(w: Walk, +m: Nat) -> Bool:
  match w:
    case Ended{}:
      False{}
    case Hold{fuel, rest}:
      False{}
    case Owed{fuel, owed}:
      Nat.is_ge(owed, m)
    case Tail{fuel, left, rest}:
      False{}

# a walk advanced by m octets it does not look at (walk.counts says when
# that is walk.more)
def walk.more.n(w: Walk, +m: Nat) -> Walk:
  match w:
    case Ended{}:
      Ended{}
    case Hold{fuel, rest}:
      Hold{fuel, rest}
    case Owed{g, owed}:
      Owed{Nat.add(g, m), Nat.sub(owed, m)}
    case Tail{fuel, left, rest}:
      Tail{fuel, left, rest}

# whether a state can be advanced by a count of octets alone, without their
# text: a whole response, a body framed by the close or by Content-Length,
# or a chunk's data that still owes at least that many
# (laws/ReadsJudgedByCount.bend)
def hear.counts(h: Hear, +m: Nat) -> Bool:
  match h:
    case Heads{fuel, asked, raw}:
      False{}
    case Whole{}:
      True{}
    case Never{}:
      True{}
    case Count{n, have}:
      True{}
    case Walking{w}:
      walk.counts(w, m)

# a state advanced by m octets it does not look at (hear.counts says when
# that is hear.more)
def hear.more.n(h: Hear, +m: Nat) -> Hear:
  match h:
    case Heads{fuel, asked, raw}:
      Heads{fuel, asked, raw}
    case Whole{}:
      Whole{}
    case Never{}:
      Never{}
    case Count{n, have}:
      Count{n, Nat.add(have, m)}
    case Walking{w}:
      Walking{walk.more.n(w, m)}

# --- a response's reason phrase (RFC 9112 §4) ---

# a reason phrase with the CR its line ended with removed; a reason-phrase
# itself holds no CR (RFC 9112 §4)
def phrase.chop.at(
  cr: Bool,
  ch: Char,
  tl: String,
  rest: Unit -> String
) -> String:
  match cr tl:
    case True{} SNil{}:
      SNil{}
    case True{} SCon{x, xt}:
      SCon{ch, rest(Unit{})}
    case False{} _:
      SCon{ch, rest(Unit{})}

# the text of a reason phrase, a final CR removed
def phrase.chop(text: String) -> String:
  match text:
    case SNil{}:
      SNil{}
    case SCon{+ch, +tl}:
      phrase.chop.at(Char.is_eq(ch, '\r'), ch, tl, _u => phrase.chop(tl))

# phrase.chop for the loop: `done` is what was walked, the last first
def phrase.trim.on(
  cr: Bool,
  ch: Char,
  tl: String,
  done: String,
  rest: String -> String
) -> String:
  match cr tl:
    case True{} SNil{}:
      rev.onto(done, "")
    case True{} SCon{x, xt}:
      rest(SCon{ch, done})
    case False{} _:
      rest(SCon{ch, done})

# phrase.chop as one loop (laws/LongWalksAreLoops.bend)
def phrase.trim(text: String, done: String) -> String:
  match text:
    case SNil{}:
      rev.onto(done, "")
    case SCon{+ch, +tl}:
      phrase.trim.on(Char.is_eq(ch, '\r'), ch, tl, done,
        d => phrase.trim(tl, d))

# what follows the status code's SP: the reason phrase; none without that SP
def phrase.code(cut: Cut) -> String:
  match cut:
    case NoCut{}:
      ""
    case Cut{before, after}:
      phrase.trim(after, "")

# what follows the version's SP: the status code, an SP and the reason
def phrase.after(cut: Cut) -> String:
  match cut:
    case NoCut{}:
      ""
    case Cut{before, after}:
      phrase.code(divide(after, " "))

# a status line's reason phrase (RFC 9112 §4: HTTP-version SP status-code SP
# [ reason-phrase ]), empty when the line has fewer than two SPs
def phrase.line(line: String) -> String:
  phrase.after(divide(line, " "))

# an interim head is skipped, any other gives the reason on its first line
def phrase.to.step(
  +ls: List<&2, String>,
  +after: String,
  skip: Bool,
  rest: Cut -> String
) -> String:
  match skip:
    case True{}:
      rest(divide(after, "\r\n\r\n"))
    case False{}:
      phrase.line(first(ls))

# a head that has ended, or none
def phrase.to.at(cut: Cut, rest: Cut -> String) -> String:
  match cut:
    case NoCut{}:
      ""
    case Cut{before, +after}:
      +ls = head.lines(before)
      phrase.to.step(ls, after, interim.skip(status.of(ls), after), rest)

# the heads in turn, at most `fuel` of them
def phrase.to.go(fuel: Nat, cut: Cut) -> String:
  match fuel:
    case 0n:
      ""
    case 1n+f:
      phrase.to.at(cut, next => phrase.to.go(f, next))

# the reason phrase of the head parse.to stops at: interim 1xx heads with
# text after them skipped, empty when no head ends
def phrase.to(+raw: String) -> String:
  phrase.to.go(String.length(raw), divide(raw, "\r\n\r\n"))
