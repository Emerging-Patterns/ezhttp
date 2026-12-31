# proofs of laws/UnquoteReadsEscapes.bend
import Base
import ../src/http.bend as Http
import ../src/qs.bend as Qs
import ../laws/UnquoteReadsEscapes.bend as Laws

# --- percent-decoding and query strings ---

def Laws.qs_toks_nil(_plus, _st):
  {==}

def Laws.qs_toks_cons(_c, _t, _plus, _st):
  {==}

def Laws.qs_tok_wide(plus, c, k, e):
  %e : {Qs.tok.wide(plus, c, k, _) == Qs.W{c} <> k(Qs.Plain{})
    : List<&2, Qs.Tok>}
  {==}

def Laws.qs_tok_open(plus, c, k, e1, e2):
  %e1 : {Qs.tok.wide(plus, c, k, _) == k(Qs.Pct{}) : List<&2, Qs.Tok>}
  %e2 : {Qs.tok.ascii(plus, c, k, _) == k(Qs.Pct{}) : List<&2, Qs.Tok>}
  {==}

def Laws.qs_tok_byte(plus, c, k, e1, e2):
  %e1 : {Qs.tok.wide(plus, c, k, _)
    == Qs.B{Qs.tok.byte(plus, c)} <> k(Qs.Plain{}) : List<&2, Qs.Tok>}
  %e2 : {Qs.tok.ascii(plus, c, k, _)
    == Qs.B{Qs.tok.byte(plus, c)} <> k(Qs.Plain{}) : List<&2, Qs.Tok>}
  {==}

def Laws.qs_byte_other(_plus, c, e):
  %e : {Bool.pick(U32, _, 32, Char.to_u32(c)) == Char.to_u32(c) : U32}
  {==}

def Laws.qs_tok_pct_hex(plus, c, k, e):
  %e : {Qs.tok.pct(plus, c, k, _) == k(Qs.Pct1{c}) : List<&2, Qs.Tok>}
  {==}

def Laws.qs_tok_pct_other(plus, c, k, e):
  %e : {Qs.tok.pct(plus, c, k, _)
    == Qs.B{37} <> Qs.tok.step(plus, Qs.Plain{}, c, k) : List<&2, Qs.Tok>}
  {==}

def Laws.qs_tok_pct1_hex(plus, d, c, k, e):
  %e : {Qs.tok.pct1(plus, d, c, k, _)
    == Qs.B{U32.add(U32.mul(Http.hex.val(d), 16), Http.hex.val(c))}
      <> k(Qs.Plain{}) : List<&2, Qs.Tok>}
  {==}

def Laws.qs_tok_pct1_other(plus, d, c, k, e):
  %e : {Qs.tok.pct1(plus, d, c, k, _)
    == Qs.B{37} <> (Qs.B{Char.to_u32(d)}
      <> Qs.tok.step(plus, Qs.Plain{}, c, k)) : List<&2, Qs.Tok>}
  {==}

def Laws.qs_tok_end_plain(_st, e):
  %e : {Qs.tok.end(_) == [] : List<&2, Qs.Tok>}
  {==}

def Laws.qs_tok_end_pct(_st, e):
  %e : {Qs.tok.end(_) == [Qs.B{37}] : List<&2, Qs.Tok>}
  {==}

def Laws.qs_tok_end_pct1(_d):
  {==}

def Laws.qs_tok_hex(_c):
  {==}

def Laws.qs_hexval_dec(u, e):
  %e : {Bool.pick(U32, _, U32.sub(u, 48),
    Bool.pick(U32, Bool.and(U32.is_ge(u, 97), U32.is_le(u, 102)),
      U32.sub(u, 87),
      Bool.pick(U32, Bool.and(U32.is_ge(u, 65), U32.is_le(u, 70)),
        U32.sub(u, 55), 16))) == U32.sub(u, 48) : U32}
  {==}

def Laws.qs_hexval_upper(u, e1, e2, e3):
  %e1 : {Bool.pick(U32, _, U32.sub(u, 48),
    Bool.pick(U32, Bool.and(U32.is_ge(u, 97), U32.is_le(u, 102)),
      U32.sub(u, 87),
      Bool.pick(U32, Bool.and(U32.is_ge(u, 65), U32.is_le(u, 70)),
        U32.sub(u, 55), 16))) == U32.sub(u, 55) : U32}
  %e2 : {Bool.pick(U32, _, U32.sub(u, 87),
    Bool.pick(U32, Bool.and(U32.is_ge(u, 65), U32.is_le(u, 70)),
      U32.sub(u, 55), 16)) == U32.sub(u, 55) : U32}
  %e3 : {Bool.pick(U32, _, U32.sub(u, 55), 16) == U32.sub(u, 55) : U32}
  {==}

def Laws.qs_hexval_lower(u, e1, e2):
  %e1 : {Bool.pick(U32, _, U32.sub(u, 48),
    Bool.pick(U32, Bool.and(U32.is_ge(u, 97), U32.is_le(u, 102)),
      U32.sub(u, 87),
      Bool.pick(U32, Bool.and(U32.is_ge(u, 65), U32.is_le(u, 70)),
        U32.sub(u, 55), 16))) == U32.sub(u, 87) : U32}
  %e2 : {Bool.pick(U32, _, U32.sub(u, 87),
    Bool.pick(U32, Bool.and(U32.is_ge(u, 65), U32.is_le(u, 70)),
      U32.sub(u, 55), 16)) == U32.sub(u, 87) : U32}
  {==}

def Laws.qs_hexval_none(u, e1, e2, e3):
  %e1 : {Bool.pick(U32, _, U32.sub(u, 48),
    Bool.pick(U32, Bool.and(U32.is_ge(u, 97), U32.is_le(u, 102)),
      U32.sub(u, 87),
      Bool.pick(U32, Bool.and(U32.is_ge(u, 65), U32.is_le(u, 70)),
        U32.sub(u, 55), 16))) == 16 : U32}
  %e2 : {Bool.pick(U32, _, U32.sub(u, 87),
    Bool.pick(U32, Bool.and(U32.is_ge(u, 65), U32.is_le(u, 70)),
      U32.sub(u, 55), 16)) == 16 : U32}
  %e3 : {Bool.pick(U32, _, U32.sub(u, 55), 16) == 16 : U32}
  {==}

# --- the loop gives what `toks` and `utf.dec` give ---
# (every law of the reading is stated of those two; `unquote` runs the loop)

# what the two make of the tokens `ts`, from where a reading stands
def spec(ts: List<&2, Qs.Tok>, r: Qs.Read) -> String:
  Qs.Read{utf, out} = r
  Http.rev.onto(out, Qs.utf.dec(ts, utf))

# what `k` makes of where the loop stands after a character
def resumed(k: Qs.Esc -> List<&2, Qs.Tok>, w: Qs.Walk) -> String:
  Qs.Walk{esc, r} = w
  spec(k(esc), r)

# the text a reading ends with when `k` reads what is left
def after(k: Qs.Utf -> String, r: Qs.Read) -> String:
  Qs.Read{utf, out} = r
  Http.rev.onto(out, k(utf))

law lead:
  for +b: U32
  for out: String
  for k: Qs.Utf -> String
  for l: Qs.Lead
  {Http.rev.onto(out, Qs.utf.lead(b, k, l)) == after(k, Qs.put.lead(b, out, l))
    : String}

def lead(b, out, k, l):
  match l:
    case Qs.Ascii{}:
      {==}
    case Qs.Bad{}:
      {==}
    case Qs.Opens{cp, left, lo, hi}:
      {==}

law idle:
  for t: Qs.Tok
  for out: String
  for k: Qs.Utf -> String
  {Http.rev.onto(out, Qs.utf.idle(t, k)) == after(k, Qs.put.idle(t, out))
    : String}

def idle(t, out, k):
  match t:
    case Qs.W{c}:
      {==}
    case Qs.B{+b}:
      lead(b, out, k, Qs.lead(b))

law more:
  for +cp: U32
  for left: Nat
  for +b: U32
  for out: String
  for k: Qs.Utf -> String
  {Http.rev.onto(out, Qs.utf.more(cp, left, b, k))
    == after(k, Qs.put.more(cp, left, b, out)) : String}

def more(cp, left, b, out, k):
  match left:
    case 0n:
      {==}
    case 1n+l:
      {==}

law byte:
  for +cp: U32
  for left: Nat
  for +b: U32
  for out: String
  for k: Qs.Utf -> String
  for fits: Bool
  {Http.rev.onto(out, Qs.utf.byte(cp, left, b, k, fits))
    == after(k, Qs.put.byte(cp, left, b, out, fits)) : String}

def byte(cp, left, b, out, k, fits):
  match fits:
    case True{}:
      more(cp, left, b, out, k)
    case False{}:
      lead(b, SCon{Qs.fffd(), out}, k, Qs.lead(b))

law need:
  for +cp: U32
  for left: Nat
  for +lo: U32
  for +hi: U32
  for t: Qs.Tok
  for out: String
  for k: Qs.Utf -> String
  {Http.rev.onto(out, Qs.utf.need(cp, left, lo, hi, t, k))
    == after(k, Qs.put.need(cp, left, lo, hi, t, out)) : String}

def need(cp, left, lo, hi, t, out, k):
  match t:
    case Qs.W{c}:
      {==}
    case Qs.B{+b}:
      byte(cp, left, b, out, k, Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)))

law step:
  for st: Qs.Utf
  for t: Qs.Tok
  for out: String
  for k: Qs.Utf -> String
  {Http.rev.onto(out, Qs.utf.step(st, t, k)) == after(k, Qs.put.step(st, t, out))
    : String}

def step(st, t, out, k):
  match st:
    case Qs.Idle{}:
      idle(t, out, k)
    case Qs.Need{cp, left, lo, hi}:
      need(cp, left, lo, hi, t, out, k)

law read:
  for +rest: List<&2, Qs.Tok>
  for r: Qs.Read
  {after(u => Qs.utf.dec(rest, u), r) == spec(rest, r) : String}

def read(rest, r):
  match r:
    case Qs.Read{utf, out}:
      {==}

# one token and those after it
law one:
  for +t: Qs.Tok
  for +rest: List<&2, Qs.Tok>
  for r: Qs.Read
  {spec(t <> rest, r) == spec(rest, Qs.put(t, r)) : String}

def one(t, rest, r):
  match r:
    case Qs.Read{+utf, +out}:
      Equal.trans(String,
        Http.rev.onto(out, Qs.utf.step(utf, t, u => Qs.utf.dec(rest, u))),
        after(u => Qs.utf.dec(rest, u), Qs.put.step(utf, t, out)),
        spec(rest, Qs.put.step(utf, t, out)),
        step(utf, t, out, u => Qs.utf.dec(rest, u)),
        read(rest, Qs.put.step(utf, t, out)))

# what is read after a character: the rest of the text
def k.of(+t: String, +plus: Bool) -> (Qs.Esc -> List<&2, Qs.Tok>):
  e => Qs.toks(t, plus, e)

law ascii:
  for +plus: Bool
  for +c: Char
  for +t: String
  for pct: Bool
  for r: Qs.Read
  {spec(Qs.tok.ascii(plus, c, k.of(t, plus), pct), r)
    == resumed(k.of(t, plus), Qs.feed.ascii(plus, c, pct, r)) : String}

def ascii(plus, c, t, pct, r):
  match pct:
    case True{}:
      {==}
    case False{}:
      one(Qs.B{Qs.tok.byte(plus, c)}, k.of(t, plus)(Qs.Plain{}), r)

law wide:
  for +plus: Bool
  for +c: Char
  for +t: String
  for wide: Bool
  for r: Qs.Read
  {spec(Qs.tok.wide(plus, c, k.of(t, plus), wide), r)
    == resumed(k.of(t, plus), Qs.feed.wide(plus, c, wide, r)) : String}

def wide(plus, c, t, wide, r):
  match wide:
    case True{}:
      one(Qs.W{c}, k.of(t, plus)(Qs.Plain{}), r)
    case False{}:
      ascii(plus, c, t, Char.is_eq(c, '%'), r)

law plain:
  for +plus: Bool
  for +c: Char
  for +t: String
  for r: Qs.Read
  {spec(Qs.tok.plain(plus, c, k.of(t, plus)), r) == resumed(k.of(t, plus), Qs.feed.plain(plus, c, r))
    : String}

def plain(plus, c, t, r):
  wide(plus, c, t, U32.is_ge(Char.to_u32(c), 128), r)

# an escape that is not one: its `%` as it stands, then the character
law broken:
  for +plus: Bool
  for +c: Char
  for +t: String
  for +r: Qs.Read
  {spec(Qs.B{37} <> Qs.tok.plain(plus, c, k.of(t, plus)), r)
    == resumed(k.of(t, plus), Qs.feed.plain(plus, c, Qs.put(Qs.B{37}, r))) : String}

def broken(plus, c, t, r):
  Equal.trans(String,
    spec(Qs.B{37} <> Qs.tok.plain(plus, c, k.of(t, plus)), r),
    spec(Qs.tok.plain(plus, c, k.of(t, plus)), Qs.put(Qs.B{37}, r)),
    resumed(k.of(t, plus), Qs.feed.plain(plus, c, Qs.put(Qs.B{37}, r))),
    one(Qs.B{37}, Qs.tok.plain(plus, c, k.of(t, plus)), r),
    plain(plus, c, t, Qs.put(Qs.B{37}, r)))

law pct:
  for +plus: Bool
  for +c: Char
  for +t: String
  for hex: Bool
  for +r: Qs.Read
  {spec(Qs.tok.pct(plus, c, k.of(t, plus), hex), r)
    == resumed(k.of(t, plus), Qs.feed.pct(plus, c, hex, r)) : String}

def pct(plus, c, t, hex, r):
  match hex:
    case True{}:
      {==}
    case False{}:
      broken(plus, c, t, r)

law pct1:
  for +plus: Bool
  for +d: Char
  for +c: Char
  for +t: String
  for hex: Bool
  for +r: Qs.Read
  {spec(Qs.tok.pct1(plus, d, c, k.of(t, plus), hex), r)
    == resumed(k.of(t, plus), Qs.feed.pct1(plus, d, c, hex, r)) : String}

def pct1(plus, d, c, t, hex, r):
  match hex:
    case True{}:
      one(Qs.B{U32.add(U32.mul(Http.hex.val(d), 16), Http.hex.val(c))},
        k.of(t, plus)(Qs.Plain{}), r)
    case False{}:
      Equal.trans(String,
        spec(Qs.B{37} <> (Qs.B{Char.to_u32(d)} <> Qs.tok.plain(plus, c, k.of(t, plus))), r),
        spec(Qs.B{Char.to_u32(d)} <> Qs.tok.plain(plus, c, k.of(t, plus)),
          Qs.put(Qs.B{37}, r)),
        resumed(k.of(t, plus), Qs.feed.plain(plus, c,
          Qs.put(Qs.B{Char.to_u32(d)}, Qs.put(Qs.B{37}, r)))),
        one(Qs.B{37}, Qs.B{Char.to_u32(d)} <> Qs.tok.plain(plus, c, k.of(t, plus)), r),
        Equal.trans(String,
          spec(Qs.B{Char.to_u32(d)} <> Qs.tok.plain(plus, c, k.of(t, plus)),
            Qs.put(Qs.B{37}, r)),
          spec(Qs.tok.plain(plus, c, k.of(t, plus)),
            Qs.put(Qs.B{Char.to_u32(d)}, Qs.put(Qs.B{37}, r))),
          resumed(k.of(t, plus), Qs.feed.plain(plus, c,
            Qs.put(Qs.B{Char.to_u32(d)}, Qs.put(Qs.B{37}, r)))),
          one(Qs.B{Char.to_u32(d)}, Qs.tok.plain(plus, c, k.of(t, plus)),
            Qs.put(Qs.B{37}, r)),
          plain(plus, c, t,
            Qs.put(Qs.B{Char.to_u32(d)}, Qs.put(Qs.B{37}, r)))))

# one character of the text
law char:
  for +plus: Bool
  for +c: Char
  for +t: String
  for esc: Qs.Esc
  for +r: Qs.Read
  {spec(Qs.tok.step(plus, esc, c, k.of(t, plus)), r)
    == resumed(k.of(t, plus), Qs.feed.esc(plus, c, esc, r)) : String}

def char(plus, c, t, esc, r):
  match esc:
    case Qs.Plain{}:
      plain(plus, c, t, r)
    case Qs.Pct{}:
      pct(plus, c, t, Qs.tok.hex(c), r)
    case Qs.Pct1{d}:
      pct1(plus, d, c, t, Qs.tok.hex(c), r)

# the end of the text
law last:
  for esc: Qs.Esc
  for +r: Qs.Read
  {spec(Qs.tok.end(esc), r) == Qs.unquote.end(Qs.Walk{esc, r}) : String}

law empty:
  for r: Qs.Read
  {spec([], r) == Qs.read.end(r) : String}

def empty(r):
  match r:
    case Qs.Read{utf, out}:
      {==}

def last(esc, r):
  match esc:
    case Qs.Plain{}:
      empty(r)
    case Qs.Pct{}:
      Equal.trans(String, spec([Qs.B{37}], r), spec([], Qs.put(Qs.B{37}, r)),
        Qs.read.end(Qs.put(Qs.B{37}, r)), one(Qs.B{37}, [], r),
        empty(Qs.put(Qs.B{37}, r)))
    case Qs.Pct1{+d}:
      Equal.trans(String, spec([Qs.B{37}, Qs.B{Char.to_u32(d)}], r),
        spec([Qs.B{Char.to_u32(d)}], Qs.put(Qs.B{37}, r)),
        Qs.read.end(Qs.put(Qs.B{Char.to_u32(d)}, Qs.put(Qs.B{37}, r))),
        one(Qs.B{37}, [Qs.B{Char.to_u32(d)}], r),
        Equal.trans(String,
          spec([Qs.B{Char.to_u32(d)}], Qs.put(Qs.B{37}, r)),
          spec([], Qs.put(Qs.B{Char.to_u32(d)}, Qs.put(Qs.B{37}, r))),
          Qs.read.end(Qs.put(Qs.B{Char.to_u32(d)}, Qs.put(Qs.B{37}, r))),
          one(Qs.B{Char.to_u32(d)}, [], Qs.put(Qs.B{37}, r)),
          empty(Qs.put(Qs.B{Char.to_u32(d)}, Qs.put(Qs.B{37}, r)))))

# the whole text, from anywhere in a reading
law loop:
  for s: String
  for +plus: Bool
  for w: Qs.Walk
  {resumed(k.of(s, plus), w) == Qs.unquote.go(s, plus, w) : String}

def loop(s, plus, w):
  match s:
    case SNil{}:
      match w:
        case Qs.Walk{esc, r}:
          last(esc, r)
    case SCon{+c, +t}:
      match w:
        case Qs.Walk{+esc, +r}:
          Equal.trans(String,
            spec(Qs.tok.step(plus, esc, c, k.of(t, plus)), r),
            resumed(k.of(t, plus), Qs.feed.esc(plus, c, esc, r)),
            Qs.unquote.go(t, plus, Qs.feed.esc(plus, c, esc, r)),
            char(plus, c, t, esc, r),
            loop(t, plus, Qs.feed.esc(plus, c, esc, r)))

def Laws.qs_unquote(s):
  Equal.sym(String,
    Qs.utf.dec(Qs.toks(s, False{}, Qs.Plain{}), Qs.Idle{}),
    Qs.unquote.go(s, False{}, Qs.Walk{Qs.Plain{}, Qs.Read{Qs.Idle{}, ""}}),
    loop(s, False{}, Qs.Walk{Qs.Plain{}, Qs.Read{Qs.Idle{}, ""}}))

