# a chunked body of under 65536 octets has no line of its framing too long,
# as today reads it and so as the machine walks it
import Base
import ../../src/http.bend as Http
import ../../src/step.bend as Step
import ../../src/chunkline.bend as Line
import ../../laws/OneOctetPerChar.bend as L1
import ./BaseEqualities.bend as M1
import ./CutBackTogether.bend as Cut
import ./ChunkTrailer.bend as T
import ./ChunkOpenLine.bend as O
import ./ChunkLineWhole.bend as Whole
import ./ChunkRead.bend as R
import ./ChunkSplit.bend as Split
import ./ChunkShorter.bend as Shorter
import ./ChunkLines.bend as Lines

law zero.le:
  for n: Nat
  {Nat.is_le(0n, n) == True{} : Bool}

def zero.le(n):
  match n:
    case 0n:
      {==}
    case 1n+_m:
      {==}

# what is under a number past the limit is under it
law small.le:
  for k: Nat
  for x: Nat
  for y: Nat
  for e1: {Nat.is_le(x, y) == True{} : Bool}
  for e2: {Nat.is_le(k, y) == False{} : Bool}
  {Nat.is_le(k, x) == False{} : Bool}

def small.le(k, x, y, e1, e2):
  match k x y:
    case 0n _ 0n:
      M1.eq.bit.absurd(&2, {Nat.is_le(0n, x) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e2))
    case 0n _ 1n+_q:
      M1.eq.bit.absurd(&2, {Nat.is_le(0n, x) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e2))
    case 1n+_j 0n _:
      {==}
    case 1n+_j 1n+_p 0n:
      M1.eq.bit.absurd(&2, {Nat.is_le(1n+_j, 1n+_p) == False{} : Bool}, e1)
    case 1n+j 1n+p 1n+q:
      small.le(j, p, q, e1, e2)

law small.lt:
  for k: Nat
  for x: Nat
  for y: Nat
  for e1: {Nat.is_le(x, y) == True{} : Bool}
  for e2: {Nat.is_le(k, y) == False{} : Bool}
  {Nat.is_lt(k, x) == False{} : Bool}

def small.lt(k, x, y, e1, e2):
  match k x y:
    case 0n _ _:
      M1.eq.bit.absurd(&2, {Nat.is_lt(0n, x) == False{} : Bool},
        Equal.trans(Bool, False{}, Nat.is_le(0n, y), True{},
          Equal.sym(Bool, Nat.is_le(0n, y), False{}, e2), zero.le(y)))
    case 1n+_j 0n _:
      {==}
    case 1n+_j 1n+_p 0n:
      M1.eq.bit.absurd(&2, {Nat.is_lt(1n+_j, 1n+_p) == False{} : Bool}, e1)
    case 1n+j 1n+p 1n+q:
      small.lt(j, p, q, e1, e2)

# a size line and its CR LF are in the text
law le.two:
  for b: Nat
  for +a: Nat
  {Nat.is_le(2n+b, Nat.add(b, 2n+a)) == True{} : Bool}

def le.two(b, a):
  match b:
    case 0n:
      zero.le(a)
    case 1n+j:
      le.two(j, a)

# and so is what is after them
law le.tail:
  for b: Nat
  for +x: Nat
  for +a: Nat
  for +e: {Nat.is_le(x, a) == True{} : Bool}
  {Nat.is_le(Nat.add(Nat.add(b, 2n), x), Nat.add(b, 2n+a)) == True{} : Bool}

def le.tail(b, x, a, e):
  match b:
    case 0n:
      e
    case 1n+j:
      le.tail(j, x, a, e)

law le.four:
  for n: Nat
  for +v: Nat
  {Nat.is_le(Nat.add(n, 4n), Nat.add(n, 4n+v)) == True{} : Bool}

def le.four(n, v):
  match n:
    case 0n:
      zero.le(v)
    case 1n+j:
      le.four(j, v)

law le.past:
  for b: Nat
  for +d: Nat
  for +a: Nat
  for +e: {Nat.is_le(d, a) == True{} : Bool}
  {Nat.is_le(d, Nat.add(b, 2n+a)) == True{} : Bool}

def le.past(b, d, a, e):
  match b:
    case 0n:
      Shorter.le.up(d, 1n+a, Shorter.le.up(d, a, e))
    case 1n+ +j:
      Shorter.le.up(d, Nat.add(j, 2n+a), le.past(j, d, a, e))

# a text that starts with a CR LF has two octets or more
law two.of:
  for +a: String
  for e: {String.starts_with(a, "\r\n") == True{} : Bool}
  {Nat.is_le(2n, String.length(a)) == True{} : Bool}

law two.cut:
  for +w: String
  {Nat.is_le(2n, String.length(SCon{'\r', SCon{'\n', w}})) == True{} : Bool}

def two.cut(w):
  zero.le(String.length(w))

def two.of(a, e):
  Equal.trans(Bool, Nat.is_le(2n, String.length(a)),
    Nat.is_le(2n, String.length(SCon{'\r', SCon{'\n', String.drop(a, 2n)}})),
    True{},
    Equal.cong(String, Bool, v => Nat.is_le(2n, String.length(v)), a,
      SCon{'\r', SCon{'\n', String.drop(a, 2n)}},
      Equal.sym(String, SCon{'\r', SCon{'\n', String.drop(a, 2n)}}, a,
        Split.starts.crlf(a, e))),
    two.cut(String.drop(a, 2n)))

def Short(g: Nat) -> Type:
  @+s: String -> @+e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool} ->
    {Step.step.lines.long(g, s) == False{} : Bool}

# the trailer section of a short text
law trailer.short:
  for c: Http.Cut
  for +s: String
  for +a: String
  for +b: Nat
  for +ec: {c == Http.divide(a, "\r\n\r\n") : Http.Cut}
  for +e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool}
  for +e2: {Nat.is_le(65536n, Nat.add(b, 2n+String.length(a))) == False{}
    : Bool}
  {Step.step.lines.trailer(Nat.add(b, 2n), s, c) == False{} : Bool}

def trailer.short(c, s, a, b, ec, e, e2):
  match c:
    case Http.NoCut{}:
      Equal.trans(Bool, Http.octs.has(s, 65536n),
        Nat.is_le(65536n, String.length(s)), False{},
        Lines.has.le(s, 65536n), e)
    case Http.Cut{+u, +v}:
      +w = {SCon{'\r', SCon{'\n', v}} : String}
      +es = {Cut.whole(a, "\r\n\r\n", u, v, ec) : {Whole.lf(u, w) == a : String}}
      +inside = {Equal.trans(Bool,
        Nat.is_le(Nat.add(String.length(u), 4n), String.length(a)),
        Nat.is_le(Nat.add(String.length(u), 4n),
          Nat.add(String.length(u), 4n+String.length(v))), True{},
        Equal.cong(Nat, Bool,
          n => Nat.is_le(Nat.add(String.length(u), 4n), n), String.length(a),
          Nat.add(String.length(u), 4n+String.length(v)),
          Equal.trans(Nat, String.length(a), String.length(Whole.lf(u, w)),
            Nat.add(String.length(u), 4n+String.length(v)),
            Equal.cong(String, Nat, x => String.length(x), a, Whole.lf(u, w),
              Equal.sym(String, Whole.lf(u, w), a, es)),
            Shorter.length.lf(u, w))),
        le.four(String.length(u), String.length(v)))
        : {Nat.is_le(Nat.add(String.length(u), 4n), String.length(a))
          == True{} : Bool}}
      small.lt(65536n,
        Nat.add(Nat.add(b, 2n), Nat.add(String.length(u), 4n)),
        Nat.add(b, 2n+String.length(a)),
        le.tail(b, Nat.add(String.length(u), 4n), String.length(a), inside), e2)

law last.short:
  for blank: Bool
  for +s: String
  for +a: String
  for +b: Nat
  for +eb: {blank == String.starts_with(a, "\r\n") : Bool}
  for +e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool}
  for +e2: {Nat.is_le(65536n, Nat.add(b, 2n+String.length(a))) == False{}
    : Bool}
  {Step.step.lines.last(Nat.add(b, 2n), s, a, blank) == False{} : Bool}

def last.short(blank, s, a, b, eb, e, e2):
  match blank:
    case True{}:
      small.lt(65536n, Nat.add(Nat.add(b, 2n), 2n),
        Nat.add(b, 2n+String.length(a)),
        le.tail(b, 2n, String.length(a),
          two.of(a, Equal.sym(Bool, True{}, String.starts_with(a, "\r\n"),
            eb))), e2)
    case False{}:
      trailer.short(Http.divide(a, "\r\n\r\n"), s, a, b, {==}, e, e2)

law data.short:
  for ready: Bool
  for +s: String
  for +a: String
  for +n: Nat
  for +b: Nat
  for +g: Nat
  for +e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool}
  for +es: {String.length(s) == Nat.add(b, 2n+String.length(a)) : Nat}
  for ih: Short(g)
  {Step.step.lines.data(a, n, ready, t => Step.step.lines.long(g, t))
    == False{} : Bool}

def data.short(ready, s, a, n, b, g, e, es, ih):
  match ready:
    case False{}:
      {==}
    case True{}:
      +w = String.drop(a, Nat.add(n, 2n))
      +le = {Equal.trans(Bool, Nat.is_le(String.length(w), String.length(s)),
        Nat.is_le(String.length(w), Nat.add(b, 2n+String.length(a))), True{},
        Equal.cong(Nat, Bool, x => Nat.is_le(String.length(w), x),
          String.length(s), Nat.add(b, 2n+String.length(a)), es),
        le.past(b, String.length(w), String.length(a),
          Shorter.drop.le(a, Nat.add(n, 2n))))
        : {Nat.is_le(String.length(w), String.length(s)) == True{} : Bool}}
      %Equal.sym(String, Http.octs.drop(a, Nat.add(n, 2n)), w,
        L1.octs_drop(a, Nat.add(n, 2n)))
        : {Step.step.lines.long(g, _) == False{} : Bool}
      ih(w, small.le(65536n, String.length(w), String.length(s), le, e))

law size.short:
  for zero: Bool
  for +s: String
  for +a: String
  for +n: Nat
  for +b: Nat
  for +g: Nat
  for +e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool}
  for +es: {String.length(s) == Nat.add(b, 2n+String.length(a)) : Nat}
  for +e2: {Nat.is_le(65536n, Nat.add(b, 2n+String.length(a))) == False{}
    : Bool}
  for ih: Short(g)
  {Step.step.lines.size(s, Nat.add(b, 2n), a, n, zero,
    t => Step.step.lines.long(g, t)) == False{} : Bool}

def size.short(zero, s, a, n, b, g, e, es, e2, ih):
  match zero:
    case True{}:
      last.short(String.starts_with(a, "\r\n"), s, a, b, {==}, e, e2)
    case False{}:
      data.short(Http.chunks.ready(a, n), s, a, n, b, g, e, es, ih)

law hex.short:
  for ok: Bool
  for +s: String
  for +before: String
  for +a: String
  for +g: Nat
  for +e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool}
  for +es: {String.length(s)
    == Nat.add(String.length(before), 2n+String.length(a)) : Nat}
  for +e2: {Nat.is_le(65536n,
    Nat.add(String.length(before), 2n+String.length(a))) == False{} : Bool}
  for ih: Short(g)
  {Step.step.lines.hex(s, before, a, ok, t => Step.step.lines.long(g, t))
    == False{} : Bool}

def hex.short(ok, s, before, a, g, e, es, e2, ih):
  match ok:
    case False{}:
      {==}
    case True{}:
      size.short(Nat.is_eq(Http.hexlen(before), 0n), s, a,
        Http.hexlen(before), String.length(before), g, e, es, e2, ih)

law head.short:
  for past: Bool
  for +s: String
  for +before: String
  for +a: String
  for +g: Nat
  for +ep: {past == False{} : Bool}
  for +e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool}
  for +es: {String.length(s)
    == Nat.add(String.length(before), 2n+String.length(a)) : Nat}
  for +e2: {Nat.is_le(65536n,
    Nat.add(String.length(before), 2n+String.length(a))) == False{} : Bool}
  for ih: Short(g)
  {Step.step.lines.head(s, before, a, past, t => Step.step.lines.long(g, t))
    == False{} : Bool}

def head.short(past, s, before, a, g, ep, e, es, e2, ih):
  match past:
    case True{}:
      ep
    case False{}:
      hex.short(Http.hex.well(Http.chunks.token(before)), s, before, a, g, e,
        es, e2, ih)

law cut.short:
  for c: Http.Cut
  for +s: String
  for +g: Nat
  for +ec: {c == Http.divide(s, "\r\n") : Http.Cut}
  for +e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool}
  for ih: Short(g)
  {Step.step.lines.at(s, c, t => Step.step.lines.long(g, t)) == False{} : Bool}

def cut.short(c, s, g, ec, e, ih):
  match c:
    case Http.NoCut{}:
      Equal.trans(Bool, Http.octs.has(s, 65536n),
        Nat.is_le(65536n, String.length(s)), False{},
        Lines.has.le(s, 65536n), e)
    case Http.Cut{+b, +a}:
      +lb = String.length(b)
      +all = {Nat.add(lb, 2n+String.length(a)) : Nat}
      +whole = {Cut.whole(s, "\r\n", b, a, ec) : {Whole.lf(b, a) == s : String}}
      +es = {Equal.trans(Nat, String.length(s), String.length(Whole.lf(b, a)),
        all, Equal.cong(String, Nat, x => String.length(x), s, Whole.lf(b, a),
          Equal.sym(String, Whole.lf(b, a), s, whole)),
        Shorter.length.lf(b, a)) : {String.length(s) == all : Nat}}
      +e2 = {Equal.trans(Bool, Nat.is_le(65536n, all),
        Nat.is_le(65536n, String.length(s)), False{},
        Equal.cong(Nat, Bool, x => Nat.is_le(65536n, x), all,
          String.length(s), Equal.sym(Nat, String.length(s), all, es)), e)
        : {Nat.is_le(65536n, all) == False{} : Bool}}
      head.short(Nat.is_lt(65534n, lb), s, b, a, g,
        small.lt(65536n, 2n+lb, all, le.two(lb, String.length(a)), e2), e, es,
        e2, ih)

# LAW: today finds no line too long in a short text
law short:
  for f: Nat
  Short(f)

def short(f):
  match f:
    case 0n:
      +_s => +_e => {==}
    case 1n+ +g:
      +s => +e => cut.short(Http.divide(s, "\r\n"), s, g, {==}, e, short(g))

# LAW: and so the machine does not stop Long in one
law never:
  for +s: String
  for +e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool}
  {O.long(R.state(s)) == False{} : Bool}

law never.use:
  for +s: String
  for +e: {Nat.is_le(65536n, String.length(s)) == False{} : Bool}
  for all: Lines.Walk(1n+String.length(s))
  for none: Short(1n+String.length(s))
  {O.long(R.state(s)) == False{} : Bool}

def never.use(s, e, all, none):
  +f = {1n+String.length(s) : Nat}
  Equal.trans(Bool, O.long(R.state(s)), Step.step.lines.long(f, s), False{},
    Equal.sym(Bool, Step.step.lines.long(f, s), O.long(R.state(s)),
      all(s, T.lt_of_le(String.length(s), String.length(s),
        Shorter.le.self(String.length(s))))),
    none(s, e))

def never(s, e):
  never.use(s, e, Lines.lines(1n+String.length(s)),
    short(1n+String.length(s)))
