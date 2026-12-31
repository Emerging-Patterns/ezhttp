# while the machine has not stopped, today's walk has not found a chunk that
# ran past its size
import Base
import ../../src/http.bend as Http
import ../../src/step.bend as Step
import ../../src/chunkline.bend as Line
import ../../laws/OneOctetPerChar.bend as L1
import ./BaseEqualities.bend as M1
import ./CutBackTogether.bend as Cut
import ./ChunkLineVerdict.bend as V
import ./ChunkLineWhole.bend as Whole
import ./ChunkLines.bend as Lines
import ./ChunkRead.bend as R
import ./ChunkSplit.bend as Split
import ./ChunkRefusal.bend as Refusal
import ./ChunkLineRun.bend as Run

# where the machine stands with m octets of a chunk's data still to come
def owing(+m: Nat) -> Line.Scan:
  Line.scan.after.data(Nat.is_eq(m, 0n), m)

# what a walk says of a text the machine has not stopped in
def Sound(g: Nat) -> Type:
  @+s: String -> @+e: {Line.scan.stops(R.state(s)) == False{} : Bool} ->
    {Step.step.torn.walk(Http.walk(g, s)) == False{} : Bool}

# two octets after a chunk's data that are not CR LF stop the machine
law torn.stops:
  for +r: String
  for +e: {Step.step.torn.at(r) == True{} : Bool}
  {Line.scan.stops(Line.scan.text(r, Line.DataCr{})) == True{} : Bool}

law torn.two:
  for cr: Bool
  for +a: Char
  for +b: Char
  for +t: String
  for +ec: {cr == Char.is_eq(a, '\r') : Bool}
  for +e: {Bool.not(String.starts_with(SCon{a, SCon{b, t}}, "\r\n"))
    == True{} : Bool}
  {Line.scan.stops(Line.scan.text(t,
    Line.scan.octet(Line.scan.cr(cr), b))) == True{} : Bool}

law torn.lf:
  for lf: Bool
  for +t: String
  for e: {Bool.not(String.starts_with.go.if("", t, lf)) == True{} : Bool}
  {Line.scan.stops(Line.scan.text(t, Line.scan.lf(lf))) == True{} : Bool}

def torn.lf(lf, t, e):
  match lf:
    case True{}:
      M1.eq.bit.absurd(&2, {Line.scan.stops(Line.scan.text(t,
          Line.scan.lf(True{}))) == True{} : Bool}, e)
    case False{}:
      %Equal.sym(Line.Scan, Line.scan.text(t, Line.Short{}), Line.Short{},
        Refusal.stuck(t, Line.Short{}, {==}))
        : {Line.scan.stops(_) == True{} : Bool}
      {==}

def torn.two(cr, a, b, t, ec, e):
  match cr:
    case True{}:
      +eq = {Equal.sym(Bool, True{}, Char.is_eq(a, '\r'), ec)
        : {Char.is_eq(a, '\r') == True{} : Bool}}
      torn.lf(Char.is_eq(b, '\n'), t,
        Equal.trans(Bool,
          Bool.not(String.starts_with.go.if("", t, Char.is_eq(b, '\n'))),
          Bool.not(String.starts_with(SCon{a, SCon{b, t}}, "\r\n")), True{},
          Equal.cong(Bool, Bool,
            v => Bool.not(String.starts_with.go.if("\n", SCon{b, t}, v)),
            True{}, Char.is_eq(a, '\r'),
            Equal.sym(Bool, Char.is_eq(a, '\r'), True{}, eq)), e))
    case False{}:
      %Equal.sym(Line.Scan, Line.scan.text(t, Line.Short{}), Line.Short{},
        Refusal.stuck(t, Line.Short{}, {==}))
        : {Line.scan.stops(_) == True{} : Bool}
      {==}

def torn.stops(r, e):
  match r:
    case SNil{}:
      M1.eq.bit.absurd(&2, {Line.scan.stops(Line.scan.text("",
          Line.DataCr{})) == True{} : Bool}, e)
    case SCon{+a, t}:
      match t:
        case SNil{}:
          M1.eq.bit.absurd(&2, {Line.scan.stops(Line.scan.text(SCon{a, ""},
              Line.DataCr{})) == True{} : Bool}, e)
        case SCon{+b, +u}:
          torn.two(Char.is_eq(a, '\r'), a, b, u, {==}, e)

# the end of a chunk's data, at `a`: its CR LF and the next chunk, or not
law data.end:
  for ready: Bool
  for +g: Nat
  for +a: String
  for +er: {ready == Bool.and(Http.octs.has(a, 2n),
    String.starts_with(a, "\r\n")) : Bool}
  for ih: Sound(g)
  for +e: {Line.scan.stops(Line.scan.text(a, Line.DataCr{})) == False{} : Bool}
  {Step.step.torn.walk(Http.walk.crlf(g, 0n, a, ready, s => Http.walk(g, s)))
    == False{} : Bool}

law ready.crlf:
  for has: Bool
  for +sw: Bool
  for e: {True{} == Bool.and(has, sw) : Bool}
  {sw == True{} : Bool}

def ready.crlf(has, sw, e):
  match has:
    case True{}:
      Equal.sym(Bool, True{}, sw, e)
    case False{}:
      M1.eq.bit.absurd(&2, {sw == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))

law torn.no:
  for torn: Bool
  for +a: String
  for +et: {torn == Step.step.torn.at(a) : Bool}
  for +e: {Line.scan.stops(Line.scan.text(a, Line.DataCr{})) == False{} : Bool}
  {torn == False{} : Bool}

def torn.no(torn, a, et, e):
  match torn:
    case False{}:
      {==}
    case True{}:
      +stops = {torn.stops(a, Equal.sym(Bool, True{}, Step.step.torn.at(a), et))
        : {Line.scan.stops(Line.scan.text(a, Line.DataCr{})) == True{} : Bool}}
      Equal.trans(Bool, True{},
        Line.scan.stops(Line.scan.text(a, Line.DataCr{})), False{},
        Equal.sym(Bool, Line.scan.stops(Line.scan.text(a, Line.DataCr{})),
          True{}, stops), e)

def data.end(ready, g, a, er, ih, e):
  match ready:
    case False{}:
      torn.no(Step.step.torn.at(a), a, {==}, e)
    case True{}:
      +sw = {ready.crlf(Http.octs.has(a, 2n), String.starts_with(a, "\r\n"), er)
        : {String.starts_with(a, "\r\n") == True{} : Bool}}
      +w = String.drop(a, 2n)
      +led = {SCon{'\r', SCon{'\n', w}} : String}
      +ea = {Split.starts.crlf(a, sw) : {led == a : String}}
      +es = {Equal.cong(String, Bool,
        v => Line.scan.stops(Line.scan.text(v, Line.DataCr{})), led, a, ea)
        : {Line.scan.stops(R.state(w))
          == Line.scan.stops(Line.scan.text(a, Line.DataCr{})) : Bool}}
      %Equal.sym(String, Http.octs.drop(a, 2n), w, L1.octs_drop(a, 2n))
        : {Step.step.torn.walk(Http.walk(g, _)) == False{} : Bool}
      ih(w, Equal.trans(Bool, Line.scan.stops(R.state(w)),
        Line.scan.stops(Line.scan.text(a, Line.DataCr{})), False{}, es, e))

# the data of a chunk, m octets of it to come
law data.sound:
  for a: String
  for m: Nat
  for +g: Nat
  for ih: Sound(g)
  for +e: {Line.scan.stops(Line.scan.text(a, owing(m))) == False{} : Bool}
  {Step.step.torn.walk(Http.walk.data(g, Http.octs.skip(a, m),
    s => Http.walk(g, s))) == False{} : Bool}

law sub.zero:
  for n: Nat
  {Nat.sub(n, 0n) == n : Nat}

def sub.zero(n):
  match n:
    case 0n:
      {==}
    case 1n+_m:
      {==}

law none.under:
  for n: Nat
  {Nat.is_lt(n, 0n) == False{} : Bool}

def none.under(n):
  match n:
    case 0n:
      {==}
    case 1n+_m:
      {==}

def data.sound(a, m, g, ih, e):
  match a m:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+_k:
      {==}
    case SCon{+c, +t} 0n:
      data.end(Bool.and(Http.octs.has(SCon{c, t}, 2n),
          String.starts_with(SCon{c, t}, "\r\n")), g, SCon{c, t}, {==}, ih, e)
    case SCon{+c, +t} 1n+ +k:
      %Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, none.under(k))
        : {Step.step.torn.walk(Http.walk.data(g, Http.octs.skip.step(_, 1n+k, c,
          t, _u => Http.octs.skip(t, Nat.sub(k, 0n))), s => Http.walk(g, s)))
          == False{} : Bool}
      %Equal.sym(Nat, Nat.sub(k, 0n), k, sub.zero(k))
        : {Step.step.torn.walk(Http.walk.data(g, Http.octs.skip(t, _),
          s => Http.walk(g, s))) == False{} : Bool}
      data.sound(t, k, g, ih, e)

# the last chunk
law trail.sound:
  for ended: Bool
  for +g: Nat
  for +s: String
  {Step.step.torn.walk(Http.walk.trail(g, s, ended)) == False{} : Bool}

def trail.sound(ended, g, s):
  match ended:
    case True{}:
      {==}
    case False{}:
      {==}

law size.sound:
  for zero: Bool
  for +g: Nat
  for +s: String
  for +a: String
  for +n: Nat
  for +len: Nat
  for +ez: {zero == Nat.is_eq(n, 0n) : Bool}
  for ih: Sound(g)
  for +e: {Line.scan.stops(Line.scan.text(a, V.sized(zero, n, len))) == False{}
    : Bool}
  {Step.step.torn.walk(Http.walk.size(g, s, a, n, zero, t => Http.walk(g, t)))
    == False{} : Bool}

def size.sound(zero, g, s, a, n, len, ez, ih, e):
  match zero:
    case True{}:
      trail.sound(Http.chunks.trailer(a), g, s)
    case False{}:
      +eo = {Equal.cong(Bool, Line.Scan,
        v => Line.scan.after.data(v, n), False{}, Nat.is_eq(n, 0n), ez)
        : {Line.Octets{n} == owing(n) : Line.Scan}}
      data.sound(a, n, g, ih,
        Equal.trans(Bool, Line.scan.stops(Line.scan.text(a, owing(n))),
          Line.scan.stops(Line.scan.text(a, Line.Octets{n})), False{},
          Equal.cong(Line.Scan, Bool,
            v => Line.scan.stops(Line.scan.text(a, v)), owing(n),
            Line.Octets{n},
            Equal.sym(Line.Scan, Line.Octets{n}, owing(n), eo)), e))

# a size line's verdict that the machine goes on from
law hex.sound:
  for ok: Bool
  for +g: Nat
  for +s: String
  for +before: String
  for +a: String
  for ih: Sound(g)
  for +e: {Line.scan.stops(Line.scan.text(a, V.judged(ok, Http.hexlen(before),
    String.length(before)))) == False{} : Bool}
  {Step.step.torn.walk(Http.walk.hex(g, s, before, a, ok,
    t => Http.walk(g, t))) == False{} : Bool}

def hex.sound(ok, g, s, before, a, ih, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      size.sound(Nat.is_eq(Http.hexlen(before), 0n), g, s, a,
        Http.hexlen(before), String.length(before), {==}, ih, e)

law held.sound:
  for long: Bool
  for +g: Nat
  for +s: String
  for +before: String
  for +a: String
  for ih: Sound(g)
  for +e: {Line.scan.stops(Line.scan.text(a, V.held(long, V.judged(
    Http.hex.well(Http.chunks.token(before)), Http.hexlen(before),
    String.length(before))))) == False{} : Bool}
  {Step.step.torn.walk(Http.walk.hex(g, s, before, a,
    Http.hex.well(Http.chunks.token(before)), t => Http.walk(g, t)))
    == False{} : Bool}

def held.sound(long, g, s, before, a, ih, e):
  match long:
    case True{}:
      M1.eq.bit.absurd(&2, {Step.step.torn.walk(Http.walk.hex(g, s, before, a,
          Http.hex.well(Http.chunks.token(before)), t => Http.walk(g, t)))
          == False{} : Bool},
        Equal.trans(Bool, False{},
          Line.scan.stops(Line.scan.text(a, Line.Long{})), True{},
          Equal.sym(Bool, Line.scan.stops(Line.scan.text(a, Line.Long{})),
            False{}, e),
          Equal.cong(Line.Scan, Bool, v => Line.scan.stops(v),
            Line.scan.text(a, Line.Long{}), Line.Long{},
            Refusal.stuck(a, Line.Long{}, {==}))))
    case False{}:
      hex.sound(Http.hex.well(Http.chunks.token(before)), g, s, before, a, ih,
        e)

law cut.sound:
  for c: Http.Cut
  for +s: String
  for +g: Nat
  for +ec: {c == Http.divide(s, "\r\n") : Http.Cut}
  for +e: {Line.scan.stops(R.state(s)) == False{} : Bool}
  for ih: Sound(g)
  {Step.step.torn.walk(Http.walk.at(g, s, c, t => Http.walk(g, t))) == False{}
    : Bool}

def cut.sound(c, s, g, ec, e, ih):
  match c:
    case Http.NoCut{}:
      {==}
    case Http.Cut{+b, +a}:
      +ep = {Lines.plain.of(Http.Cut{b, a}, s, ec) : {Run.plain(b) == True{}
        : Bool}}
      +es = {Cut.whole(s, "\r\n", b, a, ec) : {Whole.lf(b, a) == s : String}}
      +v = V.verdict(b)
      +et = {Equal.trans(Line.Scan, R.state(s), R.state(Whole.lf(b, a)),
        Line.scan.text(a, v),
        Equal.cong(String, Line.Scan, x => R.state(x), s, Whole.lf(b, a),
          Equal.sym(String, Whole.lf(b, a), s, es)), Lines.after(b, a, ep))
        : {R.state(s) == Line.scan.text(a, v) : Line.Scan}}
      held.sound(Nat.is_lt(65534n, String.length(b)), g, s, b, a, ih,
        Equal.trans(Bool, Line.scan.stops(Line.scan.text(a, v)),
          Line.scan.stops(R.state(s)), False{},
          Equal.cong(Line.Scan, Bool, x => Line.scan.stops(x),
            Line.scan.text(a, v), R.state(s),
            Equal.sym(Line.Scan, R.state(s), Line.scan.text(a, v), et)), e))

# LAW: a text the machine has not stopped in has no chunk past its size
law sound:
  for f: Nat
  Sound(f)

def sound(f):
  match f:
    case 0n:
      +_s => +_e => {==}
    case 1n+ +g:
      +s => +e => cut.sound(Http.divide(s, "\r\n"), s, g, {==}, e, sound(g))
