# ezhttp/src/qs: percent-decoding (RFC 3986 §2.1) and query strings
# (application/x-www-form-urlencoded, WHATWG URL §5), the way Python's
# urllib.parse.unquote, unquote_plus, quote_plus, urlencode and
# parse_qsl(keep_blank_values=True) do them. Decoded bytes are read as UTF-8
# (RFC 3629 §4), each maximal subpart of an ill-formed sequence replaced by
# one U+FFFD (Unicode §3.9), as Python's errors="replace" does. Pure.
# What is guaranteed is under laws/, such as laws/UnquoteReadsEscapes.bend.
import Base
import ./pct.bend as Pct
import ./http.bend as Http

# a name and a value, as a query field or a cookie: a reusable pair, so a
# list of them can be looked up more than once
def Kv() -> Data:
  Sigma<&2, &2, String, _ => String>

# --- percent-decoding: text to bytes (laws/UnquoteReadsEscapes.bend) ---

# one piece of a string being decoded: a byte of an ASCII run, or a
# character outside ASCII, which is kept as it is and ends the run
type Tok is Data:
  B{byte: U32}
  W{c: Char}

# where the decoding stands: in plain text, after `%`, or after `%` and one
# hex digit (kept)
type Esc is Data:
  Plain{}
  Pct{}
  Pct1{d: Char}

# whether a character is a hex digit (`0`-`9`, `A`-`F`, `a`-`f`)
def tok.hex(c: Char) -> Bool:
  U32.is_lt(Http.hex.val(c), 16)

# the byte a plain ASCII character stands for: `+` is a space when `plus`
def tok.byte(plus: Bool, +c: Char) -> U32:
  Bool.pick(U32, Bool.and(plus, Char.is_eq(c, '+')), 32, Char.to_u32(c))

# a plain ASCII character: `%` opens an escape, any other is its byte
def tok.ascii(
  plus: Bool,
  +c: Char,
  k: Esc -> List<&2, Tok>,
  pct: Bool
) -> List<&2, Tok>:
  match pct:
    case True{}:
      k(Pct{})
    case False{}:
      B{tok.byte(plus, c)} <> k(Plain{})

# a plain character once it is known whether it is outside ASCII
def tok.wide(
  plus: Bool,
  +c: Char,
  k: Esc -> List<&2, Tok>,
  wide: Bool
) -> List<&2, Tok>:
  match wide:
    case True{}:
      W{c} <> k(Plain{})
    case False{}:
      tok.ascii(plus, c, k, Char.is_eq(c, '%'))

# a character in plain text
def tok.plain(plus: Bool, +c: Char, k: Esc -> List<&2, Tok>) -> List<&2, Tok>:
  tok.wide(plus, c, k, U32.is_ge(Char.to_u32(c), 128))

# a character after `%`: a hex digit is kept, anything else leaves the `%`
# as written
def tok.pct(
  plus: Bool,
  +c: Char,
  k: Esc -> List<&2, Tok>,
  hex: Bool
) -> List<&2, Tok>:
  match hex:
    case True{}:
      k(Pct1{c})
    case False{}:
      B{37} <> tok.plain(plus, c, k)

# a character after `%` and a hex digit: a second hex digit makes the byte
# they name, anything else leaves `%` and the digit as written
def tok.pct1(
  plus: Bool,
  +d: Char,
  +c: Char,
  k: Esc -> List<&2, Tok>,
  hex: Bool
) -> List<&2, Tok>:
  match hex:
    case True{}:
      B{U32.add(U32.mul(Http.hex.val(d), 16), Http.hex.val(c))} <> k(Plain{})
    case False{}:
      B{37} <> (B{Char.to_u32(d)} <> tok.plain(plus, c, k))

# one character where the decoding stands
def tok.step(
  plus: Bool,
  st: Esc,
  +c: Char,
  k: Esc -> List<&2, Tok>
) -> List<&2, Tok>:
  match st:
    case Plain{}:
      tok.plain(plus, c, k)
    case Pct{}:
      tok.pct(plus, c, k, tok.hex(c))
    case Pct1{d}:
      tok.pct1(plus, d, c, k, tok.hex(c))

# the end of the text: an escape left open is written as it stands
def tok.end(st: Esc) -> List<&2, Tok>:
  match st:
    case Plain{}:
      []
    case Pct{}:
      [B{37}]
    case Pct1{d}:
      [B{37}, B{Char.to_u32(d)}]

# a string as bytes and wide characters, character by character
def toks(s: String, +plus: Bool, st: Esc) -> List<&2, Tok>:
  match s:
    case SNil{}:
      tok.end(st)
    case SCon{+c, t}:
      tok.step(plus, st, c, st2 => toks(t, plus, st2))

# --- UTF-8 decoding with replacement ---
# laws/Utf8DecodesWithReplacement.bend

# where the UTF-8 decoding stands: between characters, or inside a sequence
# with code point bits `cp` so far, needing a byte in lo..hi and `left` more
# continuation bytes after it
type Utf is Data:
  Idle{}
  Need{cp: U32, left: Nat, lo: U32, hi: U32}

# what a byte between characters is: ASCII, the lead of a sequence (its bits,
# then what the sequence needs next), or a byte no sequence starts with
type Lead is Data:
  Ascii{}
  Bad{}
  Opens{cp: U32, left: Nat, lo: U32, hi: U32}

# F4: the last lead, up to U+10FFFF; F5 to FF lead nothing
def lead.f4(f4: Bool) -> Lead:
  match f4:
    case True{}:
      Opens{4, 2n, 128, 143}
    case False{}:
      Bad{}

# F1 to F3, else F4 and up
def lead.f1(+b: U32, lt: Bool) -> Lead:
  match lt:
    case True{}:
      Opens{U32.and(b, 7), 2n, 128, 191}
    case False{}:
      lead.f4(U32.is_eq(b, 244))

# F0 (no overlong four-byte form), else F1 and up
def lead.f0(+b: U32, f0: Bool) -> Lead:
  match f0:
    case True{}:
      Opens{0, 2n, 144, 191}
    case False{}:
      lead.f1(b, U32.is_lt(b, 244))

# EE and EF, else F0 and up
def lead.ee(+b: U32, lt: Bool) -> Lead:
  match lt:
    case True{}:
      Opens{U32.and(b, 15), 1n, 128, 191}
    case False{}:
      lead.f0(b, U32.is_eq(b, 240))

# ED (no surrogates), else EE and up
def lead.ed(+b: U32, ed: Bool) -> Lead:
  match ed:
    case True{}:
      Opens{13, 1n, 128, 159}
    case False{}:
      lead.ee(b, U32.is_lt(b, 240))

# E1 to EC, else ED and up
def lead.e1(+b: U32, lt: Bool) -> Lead:
  match lt:
    case True{}:
      Opens{U32.and(b, 15), 1n, 128, 191}
    case False{}:
      lead.ed(b, U32.is_eq(b, 237))

# E0 (no overlong three-byte form), else E1 and up
def lead.e0(+b: U32, e0: Bool) -> Lead:
  match e0:
    case True{}:
      Opens{0, 1n, 160, 191}
    case False{}:
      lead.e1(b, U32.is_lt(b, 237))

# C2 to DF, else E0 and up
def lead.two(+b: U32, lt: Bool) -> Lead:
  match lt:
    case True{}:
      Opens{U32.and(b, 31), 0n, 128, 191}
    case False{}:
      lead.e0(b, U32.is_eq(b, 224))

# 80 to C1 (continuation bytes, overlong two-byte leads), else C2 and up
def lead.low(+b: U32, lt: Bool) -> Lead:
  match lt:
    case True{}:
      Bad{}
    case False{}:
      lead.two(b, U32.is_lt(b, 224))

# ASCII, else 80 and up
def lead.ascii(+b: U32, lt: Bool) -> Lead:
  match lt:
    case True{}:
      Ascii{}
    case False{}:
      lead.low(b, U32.is_lt(b, 194))

# what a byte between characters is (RFC 3629 §4, Unicode Table 3-7)
def lead(+b: U32) -> Lead:
  lead.ascii(b, U32.is_lt(b, 128))

# U+FFFD REPLACEMENT CHARACTER
def fffd() -> Char:
  Chr{65533}

# a continuation byte's six bits after the code point so far
def utf.add(+cp: U32, +b: U32) -> U32:
  U32.or(U32.shln(cp, 6n), U32.and(b, 63))

# a byte between characters, as its lead says
def utf.lead(+b: U32, k: Utf -> String, l: Lead) -> String:
  match l:
    case Ascii{}:
      SCon{Chr{b}, k(Idle{})}
    case Bad{}:
      SCon{fffd(), k(Idle{})}
    case Opens{cp, left, lo, hi}:
      k(Need{cp, left, lo, hi})

# a piece between characters
def utf.idle(t: Tok, k: Utf -> String) -> String:
  match t:
    case W{c}:
      SCon{c, k(Idle{})}
    case B{+b}:
      utf.lead(b, k, lead(b))

# a continuation byte that fits: the character ends, or more are needed
def utf.more(+cp: U32, left: Nat, +b: U32, k: Utf -> String) -> String:
  match left:
    case 0n:
      SCon{Chr{utf.add(cp, b)}, k(Idle{})}
    case 1n+l:
      k(Need{utf.add(cp, b), l, 128, 191})

# a byte inside a sequence: it continues it when it fits, else the sequence
# so far is one U+FFFD and the byte is read again between characters
def utf.byte(
  +cp: U32,
  left: Nat,
  +b: U32,
  k: Utf -> String,
  fits: Bool
) -> String:
  match fits:
    case True{}:
      utf.more(cp, left, b, k)
    case False{}:
      SCon{fffd(), utf.lead(b, k, lead(b))}

# a piece inside a sequence: a wide character ends it unfinished
def utf.need(
  +cp: U32,
  left: Nat,
  +lo: U32,
  +hi: U32,
  t: Tok,
  k: Utf -> String
) -> String:
  match t:
    case W{c}:
      SCon{fffd(), SCon{c, k(Idle{})}}
    case B{+b}:
      utf.byte(cp, left, b, k, Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)))

# one piece where the decoding stands
def utf.step(st: Utf, t: Tok, k: Utf -> String) -> String:
  match st:
    case Idle{}:
      utf.idle(t, k)
    case Need{cp, left, lo, hi}:
      utf.need(cp, left, lo, hi, t, k)

# the end of the pieces: a sequence left unfinished is one U+FFFD
def utf.end(st: Utf) -> String:
  match st:
    case Idle{}:
      ""
    case Need{cp, left, lo, hi}:
      SCon{fffd(), ""}

# pieces as text, piece by piece
def utf.dec(ts: List<&2, Tok>, st: Utf) -> String:
  match ts:
    case []:
      utf.end(st)
    case t <> rest:
      utf.step(st, t, st2 => utf.dec(rest, st2))

# --- the decoders ---
# laws/UnquoteReadsEscapes.bend, laws/UnquotePlusReadsSpaces.bend

# --- the same reading in one loop, holding no continuation ---
#
# `toks` and `utf.dec` above say what is read; each holds a continuation for
# every character, and a JavaScript build runs out of stack a few thousand
# characters in. `unquote.go` reads a character, puts what it completes onto
# the text so far, kept last character first, and goes on
# (proofs/UnquoteReadsEscapes.bend proves it gives what they give)

# what has been read: where UTF-8 stands, and the characters, the last first
type Read is Data:
  Read{utf: Utf, out: String}

# and where the escapes stand
type Walk is Data:
  Walk{esc: Esc, read: Read}

# the characters of `out`, last first, put in front of `tail`
def rev.onto(out: String, tail: String) -> String:
  match out:
    case SNil{}:
      tail
    case SCon{c, r}:
      rev.onto(r, SCon{c, tail})

# `utf.lead`, onto the text so far
def put.lead(+b: U32, out: String, l: Lead) -> Read:
  match l:
    case Ascii{}:
      Read{Idle{}, SCon{Chr{b}, out}}
    case Bad{}:
      Read{Idle{}, SCon{fffd(), out}}
    case Opens{cp, left, lo, hi}:
      Read{Need{cp, left, lo, hi}, out}

# `utf.idle`
def put.idle(t: Tok, out: String) -> Read:
  match t:
    case W{c}:
      Read{Idle{}, SCon{c, out}}
    case B{+b}:
      put.lead(b, out, lead(b))

# `utf.more`
def put.more(+cp: U32, left: Nat, +b: U32, out: String) -> Read:
  match left:
    case 0n:
      Read{Idle{}, SCon{Chr{utf.add(cp, b)}, out}}
    case 1n+l:
      Read{Need{utf.add(cp, b), l, 128, 191}, out}

# `utf.byte`
def put.byte(+cp: U32, left: Nat, +b: U32, out: String, fits: Bool) -> Read:
  match fits:
    case True{}:
      put.more(cp, left, b, out)
    case False{}:
      put.lead(b, SCon{fffd(), out}, lead(b))

# `utf.need`
def put.need(
  +cp: U32,
  left: Nat,
  +lo: U32,
  +hi: U32,
  t: Tok,
  out: String
) -> Read:
  match t:
    case W{c}:
      Read{Idle{}, SCon{c, SCon{fffd(), out}}}
    case B{+b}:
      put.byte(cp, left, b, out, Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)))

# `utf.step`
def put.step(st: Utf, t: Tok, out: String) -> Read:
  match st:
    case Idle{}:
      put.idle(t, out)
    case Need{cp, left, lo, hi}:
      put.need(cp, left, lo, hi, t, out)

# one byte or character read
def put(t: Tok, r: Read) -> Read:
  Read{utf, out} = r
  put.step(utf, t, out)

# `tok.ascii`
def feed.ascii(plus: Bool, +c: Char, pct: Bool, r: Read) -> Walk:
  match pct:
    case True{}:
      Walk{Pct{}, r}
    case False{}:
      Walk{Plain{}, put(B{tok.byte(plus, c)}, r)}

# `tok.wide`
def feed.wide(plus: Bool, +c: Char, wide: Bool, r: Read) -> Walk:
  match wide:
    case True{}:
      Walk{Plain{}, put(W{c}, r)}
    case False{}:
      feed.ascii(plus, c, Char.is_eq(c, '%'), r)

# `tok.plain`
def feed.plain(plus: Bool, +c: Char, r: Read) -> Walk:
  feed.wide(plus, c, U32.is_ge(Char.to_u32(c), 128), r)

# `tok.pct`
def feed.pct(plus: Bool, +c: Char, hex: Bool, r: Read) -> Walk:
  match hex:
    case True{}:
      Walk{Pct1{c}, r}
    case False{}:
      feed.plain(plus, c, put(B{37}, r))

# `tok.pct1`
def feed.pct1(plus: Bool, +d: Char, +c: Char, hex: Bool, r: Read) -> Walk:
  match hex:
    case True{}:
      Walk{Plain{},
        put(B{U32.add(U32.mul(Http.hex.val(d), 16), Http.hex.val(c))}, r)}
    case False{}:
      feed.plain(plus, c, put(B{Char.to_u32(d)}, put(B{37}, r)))

# `tok.step`: one character of the text read
def feed.esc(plus: Bool, +c: Char, esc: Esc, r: Read) -> Walk:
  match esc:
    case Plain{}:
      feed.plain(plus, c, r)
    case Pct{}:
      feed.pct(plus, c, tok.hex(c), r)
    case Pct1{d}:
      feed.pct1(plus, d, c, tok.hex(c), r)

# `tok.step`, from where the walk stands
def feed(plus: Bool, +c: Char, w: Walk) -> Walk:
  Walk{esc, r} = w
  feed.esc(plus, c, esc, r)

# the text read, the right way round, a sequence left open marked
def read.end(r: Read) -> String:
  Read{utf, out} = r
  rev.onto(out, utf.end(utf))

# what is left open of an escape is read as it stands (`tok.end`)
def unquote.end(w: Walk) -> String:
  Walk{esc, r} = w
  match esc:
    case Plain{}:
      read.end(r)
    case Pct{}:
      read.end(put(B{37}, r))
    case Pct1{d}:
      read.end(put(B{Char.to_u32(d)}, put(B{37}, r)))

def unquote.go(s: String, +plus: Bool, w: Walk) -> String:
  match s:
    case SNil{}:
      unquote.end(w)
    case SCon{+c, t}:
      unquote.go(t, plus, feed(plus, c, w))

# percent-decode a string, as urllib.parse.unquote
def unquote(s: String) -> String:
  unquote.go(s, False{}, Walk{Plain{}, Read{Idle{}, ""}})

# percent-decode a string with `+` as a space, as urllib.parse.unquote_plus
def unquote.plus(s: String) -> String:
  unquote.go(s, True{}, Walk{Plain{}, Read{Idle{}, ""}})

# --- quote_plus and urlencode ---
# laws/QuotePlusWritesSpaces.bend, laws/UrlencodeJoinsPairs.bend

# one character: a space as `+`, any other as quote_component writes it
def plus.one(+cp: U32, rest: String, space: Bool) -> String:
  match space:
    case True{}:
      SCon{'+', rest}
    case False{}:
      Pct.one(False{}, cp, rest)

# percent-encode a string with a space as `+`, as urllib.parse.quote_plus
def quote.plus(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{+cp}, tail}:
      plus.one(cp, quote.plus(tail), U32.is_eq(cp, 32))

# one name and value as `name=value`, both quote_plus'd
def form.pair(name: String, value: String) -> String:
  quote.plus(name) ++ "=" ++ quote.plus(value)

# the pairs after the first, each after an `&`
def form.more(ps: List<&2, Kv()>) -> String:
  match ps:
    case []:
      ""
    case (name, value) <> t:
      "&" ++ form.pair(name, value) ++ form.more(t)

# pairs as a query string, as urllib.parse.urlencode
def urlencode(ps: List<&2, Kv()>) -> String:
  match ps:
    case []:
      ""
    case (name, value) <> t:
      form.pair(name, value) ++ form.more(t)

# --- parse_query and query_get ---
# laws/ParseQuerySplitsPairs.bend, laws/QueryGetLastWins.bend

# one character put back in front of what the rest of the cut found
def cut.push(+c: Char, m: Maybe<&2, Kv()>) -> Maybe<&2, Kv()>:
  match m:
    case None{}:
      None{}
    case Some{(before, after)}:
      Some{(SCon{c, before}, after)}

# one character of the cut: the first `=` ends the text before it
def cut.at(
  +c: Char,
  t: String,
  eq: Bool,
  rest: Unit -> Maybe<&2, Kv()>
) -> Maybe<&2, Kv()>:
  match eq:
    case True{}:
      Some{("", t)}
    case False{}:
      cut.push(c, rest(Unit{}))

# a string cut at its first `=`: the text before it and the text after it,
# none when it holds no `=`
def cut(s: String) -> Maybe<&2, Kv()>:
  match s:
    case SNil{}:
      None{}
    case SCon{+c, +t}:
      cut.at(c, t, Char.is_eq(c, '='), _u => cut(t))

# a field once it is cut: the name before its first `=` and the value after
# it, or all name and an empty value when it has no `=`
def field.of(m: Maybe<&2, Kv()>, whole: String) -> Kv():
  match m:
    case None{}:
      (unquote.plus(whole), "")
    case Some{(name, value)}:
      (unquote.plus(name), unquote.plus(value))

# one field as its name and value
def field(+piece: String) -> Kv():
  field.of(cut(piece), piece)

# one piece in front of the rest's fields, skipped when empty
def fields.put(
  +piece: String,
  rest: List<&2, Kv()>,
  empty: Bool
) -> List<&2, Kv()>:
  match empty:
    case True{}:
      rest
    case False{}:
      field(piece) <> rest

# the pieces as fields, in order
def fields(ps: List<&2, String>) -> List<&2, Kv()>:
  match ps:
    case []:
      []
    case +p <> t:
      fields.put(p, fields(t), String.is_empty(p))

# a query string as its name and value pairs, as
# urllib.parse.parse_qsl(text, keep_blank_values=True)
def parse(text: String) -> List<&2, Kv()>:
  fields(String.split(text, '&'))

# the value a later pair gives, else this pair's when it is named
def get.pick(
  later: Maybe<&2, String>,
  value: String,
  hit: Bool
) -> Maybe<&2, String>:
  match later hit:
    case Some{x} _:
      Some{x}
    case None{} True{}:
      Some{value}
    case None{} False{}:
      None{}

# the value of the last pair with this name, none when no pair has it
def get(ps: List<&2, Kv()>, +name: String) -> Maybe<&2, String>:
  match ps:
    case []:
      None{}
    case (key, value) <> t:
      get.pick(get(t, name), value, String.eq(key, name))

# --- received octets as text (laws/OctetsDecodeAsUtf8.bend) ---

# octets, one character each, as the pieces utf.dec reads: what the laws say
# a received text is decoded from
def octets.toks(s: String) -> List<&2, Tok>:
  match s:
    case SNil{}:
      []
    case SCon{c, t}:
      B{Char.to_u32(c)} <> octets.toks(t)

# utf.dec puts each character in front of what the rest decodes to, so its
# calls wait for one another, and the interpreter's stack ends after some
# thousands of them. The defs below read octets as utf.step does, but keep the
# text so far, last character first, and call the rest last.

# a byte between characters, as utf.lead reads it
def text.lead(
  +b: U32,
  so_far: String,
  k: Utf -> String -> String,
  l: Lead
) -> String:
  match l:
    case Ascii{}:
      k(Idle{})(SCon{Chr{b}, so_far})
    case Bad{}:
      k(Idle{})(SCon{fffd(), so_far})
    case Opens{cp, left, lo, hi}:
      k(Need{cp, left, lo, hi})(so_far)

# a continuation byte that fits, as utf.more reads it
def text.more(
  +cp: U32,
  left: Nat,
  +b: U32,
  so_far: String,
  k: Utf -> String -> String
) -> String:
  match left:
    case 0n:
      k(Idle{})(SCon{Chr{utf.add(cp, b)}, so_far})
    case 1n+l:
      k(Need{utf.add(cp, b), l, 128, 191})(so_far)

# a byte inside a sequence, as utf.byte reads it
def text.byte(
  +cp: U32,
  left: Nat,
  +b: U32,
  so_far: String,
  k: Utf -> String -> String,
  fits: Bool
) -> String:
  match fits:
    case True{}:
      text.more(cp, left, b, so_far, k)
    case False{}:
      text.lead(b, SCon{fffd(), so_far}, k, lead(b))

# one octet where the decoding stands
def text.step(
  st: Utf,
  +b: U32,
  so_far: String,
  k: Utf -> String -> String
) -> String:
  match st:
    case Idle{}:
      text.lead(b, so_far, k, lead(b))
    case Need{cp, left, +lo, +hi}:
      text.byte(cp, left, b, so_far, k,
        Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)))

# the text of the octets left, after the text so far
def octets.text.go(o: String, st: Utf, so_far: String) -> String:
  match o:
    case SNil{}:
      String.reverse.go(so_far, utf.end(st))
    case SCon{c, t}:
      text.step(st, Char.to_u32(c), so_far, st2 => s2 => octets.text.go(t, st2, s2))

# received octets as text: decoded as UTF-8, each ill-formed sequence's
# maximal subpart one U+FFFD (laws/Utf8DecodesWithReplacement.bend)
def octets.text(o: String) -> String:
  octets.text.go(o, Idle{}, "")

# whether every octet is one of ASCII; `ok` says whether each so far was
def octets.ascii.go(s: String, ok: Bool) -> Bool:
  match s ok:
    case _ False{}:
      False{}
    case SNil{} True{}:
      True{}
    case SCon{Chr{c}, t} True{}:
      octets.ascii.go(t, U32.is_lt(c, 128))

# the octets themselves when they are ASCII, which are their own text
def octets.text.or(o: String, ascii: Bool) -> String:
  match ascii:
    case True{}:
      o
    case False{}:
      octets.text(o)

# octets.text, with nothing built for octets that are all ASCII
# (laws/AsciiTextNotDecodedAgain.bend)
def octets.text.quick(+o: String) -> String:
  octets.text.or(o, octets.ascii.go(o, True{}))

# octets.headers, by octets.text.quick
def octets.headers.quick(hs: List<&2, Http.Header>) -> List<&2, Http.Header>:
  match hs:
    case []:
      []
    case Http.H{name, value} <> t:
      Http.H{octets.text.quick(name), octets.text.quick(value)}
        <> octets.headers.quick(t)

# received header fields as text, name and value each decoded
def octets.headers(hs: List<&2, Http.Header>) -> List<&2, Http.Header>:
  match hs:
    case []:
      []
    case Http.H{name, value} <> t:
      Http.H{octets.text(name), octets.text(value)} <> octets.headers(t)

# --- a request target ---

# one character of the path; the first `?` ends it
def target.path.at(end: Bool, ch: Char, more: Unit -> String) -> String:
  match end:
    case True{}:
      ""
    case False{}:
      SCon{ch, more(Unit{})}

# a request target up to its first `?`
def target.path(target: String) -> String:
  match target:
    case SNil{}:
      ""
    case SCon{+hd, +tl}:
      target.path.at(Char.is_eq(hd, '?'), hd, _u => target.path(tl))

# what is left after the first `?`, looked for one character at a time
def target.query.at(end: Bool, tl: String, more: Unit -> String) -> String:
  match end:
    case True{}:
      tl
    case False{}:
      more(Unit{})

# a request target after its first `?`, "" when it has none
def target.query(target: String) -> String:
  match target:
    case SNil{}:
      ""
    case SCon{+hd, +tl}:
      target.query.at(Char.is_eq(hd, '?'), tl, _u => target.query(tl))
