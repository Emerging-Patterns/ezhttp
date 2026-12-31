# today's scan and decode of a chunked body read as the state the machine
# stops in, and the data it kept
import Base
import ../../src/http.bend as Http
import ../../src/step.bend as Step
import ../../src/chunkline.bend as Line
import ../../laws/OneOctetPerChar.bend as L1
import ./BaseEqualities.bend as M1
import ./CutBackTogether.bend as Cut
import ./ChunksSettled.bend as C
import ./ChunkLineRun.bend as Run
import ./ChunkLineVerdict.bend as V
import ./ChunkTrailer.bend as T
import ./ChunkOpenLine.bend as O
import ./ChunkLineWhole.bend as Whole
import ./ChunkData.bend as D
import ./ChunkSplit.bend as Split
import ./ChunkPlain.bend as Plain
import ./ChunkShorter.bend as Shorter
import ./ChunkLines.bend as Lines

def start() -> Line.Scan:
  Line.scan.start()

def state(s: String) -> Line.Scan:
  Line.scan.text(s, start())

def data(s: String) -> String:
  Line.scan.data(s, start())

# what a body that stopped in `s` with the data `d` reads as
def reads(s: Line.Scan, d: String) -> C.Read:
  match s:
    case Line.Finished{_clean}:
      C.Yes{d}
    case Line.Trail{_m, _total, _run}:
      C.Yes{d}
    case Line.BadSize{}:
      C.No{Http.chunk.bad()}
    case _:
      C.No{Http.chunk.short()}

# the data kept after a whole line is kept from its verdict on
law data.after:
  for +b: String
  for +a: String
  for +ep: {Run.plain(b) == True{} : Bool}
  {data(Whole.lf(b, a)) == Line.scan.data(a, V.verdict(b)) : String}

def data.after(b, a, ep):
  +x = state(b)
  +y = Line.scan.octet(x, '\r')
  +z = Line.scan.octet(y, '\n')
  Equal.trans(String, data(Whole.lf(b, a)), Line.scan.data(a, z),
    Line.scan.data(a, V.verdict(b)), Whole.data(b, a, ep),
    Equal.cong(Line.Scan, String, v => Line.scan.data(a, v), z, V.verdict(b),
      Equal.trans(Line.Scan, z, Whole.left(b), V.verdict(b),
        Whole.by.cr(b, "", ep), V.line(b))))

# --- the states after the last chunk ---

# in the trailer section, at its end, or past its limit
def trailing(s: Line.Scan) -> Bool:
  match s:
    case Line.Trail{_m, _total, _run}:
      True{}
    case Line.Finished{_clean}:
      True{}
    case Line.Long{}:
      True{}
    case _:
      False{}

law within.trailing:
  for over: Bool
  for +s: Line.Scan
  for +e: {trailing(s) == True{} : Bool}
  {trailing(Line.scan.within(over, s)) == True{} : Bool}

def within.trailing(over, s, e):
  match over:
    case True{}:
      {==}
    case False{}:
      e

law going.trailing:
  for over: Bool
  for +next: Nat
  for +total: Nat
  for +run: Nat
  {trailing(Line.scan.going(over, next, total, run)) == True{} : Bool}

def going.trailing(over, next, total, run):
  match over:
    case True{}:
      {==}
    case False{}:
      {==}

law done.trailing:
  for done: Bool
  for +next: Nat
  for +total: Nat
  for +run: Nat
  {trailing(Line.scan.done(done, next, total, run)) == True{} : Bool}

def done.trailing(done, next, total, run):
  match done:
    case True{}:
      within.trailing(Nat.is_lt(65536n, total),
        Line.Finished{Nat.is_eq(run, 1n)}, {==})
    case False{}:
      going.trailing(Nat.is_le(65536n, total), next, total, 1n+run)

law octet.trailing:
  for s: Line.Scan
  for +c: Char
  for +e: {trailing(s) == True{} : Bool}
  {trailing(Line.scan.octet(s, c)) == True{} : Bool}

def octet.trailing(s, c, e):
  match s:
    case Line.Trail{+m, total, run}:
      +next = Line.scan.next(Char.is_eq(c, Line.scan.want(m)), m, c)
      done.trailing(Nat.is_eq(next, 4n), next, 1n+total, run)
    case Line.Finished{_clean}:
      {==}
    case Line.Long{}:
      {==}
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      M1.eq.bit.absurd(&2, {trailing(Line.scan.octet(s, c)) == True{} : Bool}, e)
    case Line.Octets{_left}:
      M1.eq.bit.absurd(&2, {trailing(Line.scan.octet(s, c)) == True{} : Bool}, e)
    case Line.DataCr{}:
      M1.eq.bit.absurd(&2, {trailing(Line.scan.octet(s, c)) == True{} : Bool}, e)
    case Line.DataLf{}:
      M1.eq.bit.absurd(&2, {trailing(Line.scan.octet(s, c)) == True{} : Bool}, e)
    case Line.Torn{}:
      M1.eq.bit.absurd(&2, {trailing(Line.scan.octet(s, c)) == True{} : Bool}, e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {trailing(Line.scan.octet(s, c)) == True{} : Bool}, e)
    case Line.Short{}:
      M1.eq.bit.absurd(&2, {trailing(Line.scan.octet(s, c)) == True{} : Bool}, e)

# nothing is kept of a trailer section
law keeps.trailing:
  for s: Line.Scan
  for +c: Char
  for +rest: String
  for e: {trailing(s) == True{} : Bool}
  {Line.scan.keeps(s, c, rest) == rest : String}

def keeps.trailing(s, c, rest, e):
  match s:
    case Line.Octets{_left}:
      M1.eq.bit.absurd(&2, {Line.scan.keeps(s, c, rest) == rest : String}, e)
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      {==}
    case Line.Finished{_clean}:
      {==}
    case Line.BadSize{}:
      {==}
    case Line.Long{}:
      {==}
    case Line.Short{}:
      {==}

law data.trailing:
  for a: String
  for +s: Line.Scan
  for +e: {trailing(s) == True{} : Bool}
  {Line.scan.data(a, s) == "" : String}

def data.trailing(a, s, e):
  match a:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      +next = Line.scan.octet(s, c)
      Equal.trans(String, Line.scan.data(SCon{c, t}, s),
        Line.scan.data(t, next), "",
        keeps.trailing(s, c, Line.scan.data(t, next), e),
        data.trailing(t, next, octet.trailing(s, c, e)))

law text.trailing:
  for a: String
  for +s: Line.Scan
  for +e: {trailing(s) == True{} : Bool}
  {trailing(Line.scan.text(a, s)) == True{} : Bool}

def text.trailing(a, s, e):
  match a:
    case SNil{}:
      e
    case SCon{+c, +t}:
      text.trailing(t, Line.scan.octet(s, c), octet.trailing(s, c, e))

# one that is not Long reads as whole
law reads.trailing:
  for s: Line.Scan
  for e: {trailing(s) == True{} : Bool}
  for el: {O.long(s) == False{} : Bool}
  {C.Yes{""} == reads(s, "") : C.Read}

def reads.trailing(s, e, el):
  match s:
    case Line.Trail{_m, _total, _run}:
      {==}
    case Line.Finished{_clean}:
      {==}
    case Line.Long{}:
      M1.eq.bit.absurd(&2, {C.Yes{""} == reads(Line.Long{}, "") : C.Read},
        Equal.sym(Bool, True{}, False{}, el))
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      M1.eq.bit.absurd(&2, {C.Yes{""} == reads(s, "") : C.Read}, e)
    case Line.Octets{_left}:
      M1.eq.bit.absurd(&2, {C.Yes{""} == reads(s, "") : C.Read}, e)
    case Line.DataCr{}:
      M1.eq.bit.absurd(&2, {C.Yes{""} == reads(s, "") : C.Read}, e)
    case Line.DataLf{}:
      M1.eq.bit.absurd(&2, {C.Yes{""} == reads(s, "") : C.Read}, e)
    case Line.Torn{}:
      M1.eq.bit.absurd(&2, {C.Yes{""} == reads(s, "") : C.Read}, e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {C.Yes{""} == reads(s, "") : C.Read}, e)
    case Line.Short{}:
      M1.eq.bit.absurd(&2, {C.Yes{""} == reads(s, "") : C.Read}, e)

# --- the other states ---

# a state the reading stops short in reads so
law reads.short:
  for s: Line.Scan
  for +d: String
  for e: {D.short(s) == True{} : Bool}
  {C.No{Http.chunk.short()} == reads(s, d) : C.Read}

def reads.short(s, d, e):
  match s:
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.Octets{_left}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.Short{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      M1.eq.bit.absurd(&2, {C.No{Http.chunk.short()} == C.Yes{d} : C.Read}, e)
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, {C.No{Http.chunk.short()} == C.Yes{d} : C.Read}, e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {C.No{Http.chunk.short()} == C.No{Http.chunk.bad()}
        : C.Read}, e)
    case Line.Long{}:
      {==}

# data in front of a read is data in front of what the state reads as
law join.reads:
  for s: Line.Scan
  for +x: String
  for +d: String
  {C.join(x, reads(s, d)) == reads(s, x ++ d) : C.Read}

def join.reads(s, x, d):
  match s:
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.Octets{_left}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.Short{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      {==}
    case Line.Finished{_clean}:
      {==}
    case Line.BadSize{}:
      {==}
    case Line.Long{}:
      {==}

# a line's state that is not Long stops short
law line.short:
  for s: Line.Scan
  for e: {O.ok(s, "") == True{} : Bool}
  for el: {O.long(s) == False{} : Bool}
  {D.short(s) == True{} : Bool}

def line.short(s, e, el):
  match s:
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.Long{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, el))
    case Line.Octets{_left}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, e)
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, e)
    case Line.Short{}:
      {==}

# --- chunk by chunk ---

# the claim for the fuel `g`
def Walk(g: Nat) -> Type:
  @+s: String -> @+e: {Nat.is_lt(String.length(s), g) == True{} : Bool} ->
    @+el: {O.long(state(s)) == False{} : Bool} ->
    {C.read(g, Http.divide(s, "\r\n")) == reads(state(s), data(s)) : C.Read}

# a chunk of one octet or more
law some.read:
  for +b: String
  for +a: String
  for n: Nat
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for +en: {O.long(Line.scan.text(a, Line.Octets{n})) == False{} : Bool}
  for ih: Walk(g)
  for ez: {False{} == Nat.is_eq(n, 0n) : Bool}
  for ready: Bool
  for +er: {ready == Split.crlf(String.drop(a, n)) : Bool}
  {C.data(ready, n, a, c => C.read(g, c))
    == reads(Line.scan.text(a, Line.Octets{n}),
      Line.scan.data(a, Line.Octets{n})) : C.Read}

def some.read(b, a, n, g, el, en, ih, ez, ready, er):
  match n ready:
    case 0n _:
      M1.eq.bit.absurd(&2, {C.data(ready, 0n, a, c => C.read(g, c))
        == reads(Line.scan.text(a, Line.Octets{0n}),
          Line.scan.data(a, Line.Octets{0n})) : C.Read}, ez)
    case 1n+ +m False{}:
      reads.short(Line.scan.text(a, Line.Octets{1n+m}),
        Line.scan.data(a, Line.Octets{1n+m}),
        Split.stops.short(a, m, Equal.sym(Bool, False{},
          Split.crlf(String.drop(a, 1n+m)), er),
          Nat.is_lt(String.length(a), 1n+m), {==}))
    case 1n+ +m True{}:
      +x = String.take(a, 1n+m)
      +w = String.drop(a, Nat.add(1n+m, 2n))
      +e = {Equal.sym(Bool, True{}, Split.crlf(String.drop(a, 1n+m)), er)
        : {Split.crlf(String.drop(a, 1n+m)) == True{} : Bool}}
      +ea = {Split.parts(a, 1n+m, e)
        : {a == x ++ SCon{'\r', SCon{'\n', w}} : String}}
      +es = {Split.size(a, m, e) : {String.length(x) == 1n+m : Nat}}
      +et = {Equal.trans(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}),
        Line.scan.text(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m}),
        state(w),
        Equal.cong(String, Line.Scan,
          v => Line.scan.text(v, Line.Octets{1n+m}), a,
          x ++ SCon{'\r', SCon{'\n', w}}, ea),
        Split.ready.text(x, w, m, es))
        : {Line.scan.text(a, Line.Octets{1n+m}) == state(w) : Line.Scan}}
      +ed = {Equal.trans(String, Line.scan.data(a, Line.Octets{1n+m}),
        Line.scan.data(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m}),
        x ++ data(w),
        Equal.cong(String, String,
          v => Line.scan.data(v, Line.Octets{1n+m}), a,
          x ++ SCon{'\r', SCon{'\n', w}}, ea),
        Split.ready.data(x, w, m, es))
        : {Line.scan.data(a, Line.Octets{1n+m}) == x ++ data(w) : String}}
      +ew = {Equal.trans(Bool, O.long(state(w)),
        O.long(Line.scan.text(a, Line.Octets{1n+m})), False{},
        Equal.cong(Line.Scan, Bool, v => O.long(v), state(w),
          Line.scan.text(a, Line.Octets{1n+m}),
          Equal.sym(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}), state(w),
            et)), en)
        : {O.long(state(w)) == False{} : Bool}}
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}), state(w), et)
        : {C.data(True{}, 1n+m, a, c => C.read(g, c))
          == reads(_, Line.scan.data(a, Line.Octets{1n+m})) : C.Read}
      %Equal.sym(String, Line.scan.data(a, Line.Octets{1n+m}), x ++ data(w),
        ed)
        : {C.data(True{}, 1n+m, a, c => C.read(g, c))
          == reads(state(w), _) : C.Read}
      %Equal.sym(String, Http.octs.take(a, 1n+m), x, L1.octs_take(a, 1n+m))
        : {C.join(_, C.read(g, Http.divide(
            Http.octs.drop(a, Nat.add(1n+m, 2n)), "\r\n")))
          == reads(state(w), x ++ data(w)) : C.Read}
      %Equal.sym(String, Http.octs.drop(a, Nat.add(1n+m, 2n)), w,
        L1.octs_drop(a, Nat.add(1n+m, 2n)))
        : {C.join(x, C.read(g, Http.divide(_, "\r\n")))
          == reads(state(w), x ++ data(w)) : C.Read}
      %Equal.sym(C.Read, C.read(g, Http.divide(w, "\r\n")),
        reads(state(w), data(w)),
        ih(w, Shorter.next(b, a, Nat.add(1n+m, 2n), g, el), ew))
        : {C.join(x, _) == reads(state(w), x ++ data(w)) : C.Read}
      join.reads(state(w), x, data(w))

# the last chunk
law zero.read:
  for +a: String
  for +total: Nat
  for +over: Bool
  for +en: {O.long(Line.scan.text(a,
      Line.scan.going(over, 2n, total, 0n))) == False{} : Bool}
  {C.Yes{""} == reads(Line.scan.text(a, Line.scan.going(over, 2n, total, 0n)),
    Line.scan.data(a, Line.scan.going(over, 2n, total, 0n))) : C.Read}

def zero.read(a, total, over, en):
  +s = Line.scan.going(over, 2n, total, 0n)
  +e = {going.trailing(over, 2n, total, 0n) : {trailing(s) == True{} : Bool}}
  %Equal.sym(String, Line.scan.data(a, s), "", data.trailing(a, s, e))
    : {C.Yes{""} == reads(Line.scan.text(a, s), _) : C.Read}
  reads.trailing(Line.scan.text(a, s), text.trailing(a, s, e), en)

law size.read:
  for +b: String
  for +a: String
  for +n: Nat
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for zero: Bool
  for +ez: {zero == Nat.is_eq(n, 0n) : Bool}
  for +en: {O.long(Line.scan.text(a, V.sized(zero, n, String.length(b))))
    == False{} : Bool}
  {C.size(zero, n, a, c => C.read(g, c))
    == reads(Line.scan.text(a, V.sized(zero, n, String.length(b))),
      Line.scan.data(a, V.sized(zero, n, String.length(b)))) : C.Read}

def size.read(b, a, n, g, el, ih, zero, ez, en):
  match zero:
    case True{}:
      zero.read(a, 2n+String.length(b),
        Nat.is_le(65536n, 2n+String.length(b)), en)
    case False{}:
      %Equal.sym(Bool, Http.chunks.ready(a, n), Split.crlf(String.drop(a, n)),
        Split.ready.is(a, n))
        : {C.data(_, n, a, c => C.read(g, c))
          == reads(Line.scan.text(a, Line.Octets{n}),
            Line.scan.data(a, Line.Octets{n})) : C.Read}
      some.read(b, a, n, g, el, en, ih, ez, Split.crlf(String.drop(a, n)),
        {==})

law well.read:
  for +b: String
  for +a: String
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for well: Bool
  for +en: {O.long(Line.scan.text(a, V.judged(well, Http.hexlen(b),
    String.length(b)))) == False{} : Bool}
  {C.line(well, b, a, c => C.read(g, c))
    == reads(Line.scan.text(a, V.judged(well, Http.hexlen(b),
      String.length(b))), Line.scan.data(a, V.judged(well, Http.hexlen(b),
      String.length(b)))) : C.Read}

def well.read(b, a, g, el, ih, well, en):
  match well:
    case False{}:
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.BadSize{}), Line.BadSize{},
        T.stuck.bad(a))
        : {C.No{Http.chunk.bad()}
          == reads(_, Line.scan.data(a, Line.BadSize{})) : C.Read}
      {==}
    case True{}:
      +n = Http.hexlen(b)
      size.read(b, a, n, g, el, ih, Nat.is_eq(n, 0n), {==}, en)

law over.read:
  for +b: String
  for +a: String
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for over: Bool
  for +en: {O.long(Line.scan.text(a, V.held(over,
    V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
      String.length(b))))) == False{} : Bool}
  {C.line(Http.hex.well(Http.chunks.token(b)), b, a, c => C.read(g, c))
    == reads(Line.scan.text(a, V.held(over,
      V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
        String.length(b)))), Line.scan.data(a, V.held(over,
      V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
        String.length(b))))) : C.Read}

def over.read(b, a, g, el, ih, over, en):
  match over:
    case True{}:
      M1.eq.bit.absurd(&2, {C.line(Http.hex.well(Http.chunks.token(b)), b, a,
          c => C.read(g, c))
        == reads(Line.scan.text(a, Line.Long{}),
          Line.scan.data(a, Line.Long{})) : C.Read},
        Equal.trans(Bool, False{}, O.long(Line.scan.text(a, Line.Long{})),
          True{}, Equal.sym(Bool, O.long(Line.scan.text(a, Line.Long{})),
            False{}, en),
          Equal.cong(Line.Scan, Bool, v => O.long(v),
            Line.scan.text(a, Line.Long{}), Line.Long{}, T.stuck.long(a))))
    case False{}:
      well.read(b, a, g, el, ih, Http.hex.well(Http.chunks.token(b)), en)

law cut.read:
  for c: Http.Cut
  for +s: String
  for +g: Nat
  for +ec: {c == Http.divide(s, "\r\n") : Http.Cut}
  for +el: {Nat.is_lt(String.length(s), 2n+g) == True{} : Bool}
  for +en: {O.long(state(s)) == False{} : Bool}
  for ih: Walk(g)
  {C.read(1n+g, c) == reads(state(s), data(s)) : C.Read}

def cut.read(c, s, g, ec, el, en, ih):
  match c:
    case Http.NoCut{}:
      +ep = {Lines.plain.of(Http.NoCut{}, s, ec)
        : {Run.plain(s) == True{} : Bool}}
      reads.short(state(s), data(s), line.short(state(s),
        O.line(s, start(), {==}, ep), en))
    case Http.Cut{+b, +a}:
      +ep = {Lines.plain.of(Http.Cut{b, a}, s, ec)
        : {Run.plain(b) == True{} : Bool}}
      +es = {Cut.whole(s, "\r\n", b, a, ec) : {Whole.lf(b, a) == s : String}}
      +el2 = {Equal.trans(Bool,
        Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g),
        Nat.is_lt(String.length(s), 2n+g), True{},
        Equal.cong(String, Bool, v => Nat.is_lt(String.length(v), 2n+g),
          Whole.lf(b, a), s, es), el)
        : {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}}
      +et = {Equal.trans(Line.Scan, state(s), state(Whole.lf(b, a)),
        Line.scan.text(a, V.verdict(b)),
        Equal.cong(String, Line.Scan, v => state(v), s, Whole.lf(b, a),
          Equal.sym(String, Whole.lf(b, a), s, es)),
        Lines.after(b, a, ep))
        : {state(s) == Line.scan.text(a, V.verdict(b)) : Line.Scan}}
      +ed = {Equal.trans(String, data(s), data(Whole.lf(b, a)),
        Line.scan.data(a, V.verdict(b)),
        Equal.cong(String, String, v => data(v), s, Whole.lf(b, a),
          Equal.sym(String, Whole.lf(b, a), s, es)),
        data.after(b, a, ep))
        : {data(s) == Line.scan.data(a, V.verdict(b)) : String}}
      +ev = {Equal.trans(Bool, O.long(Line.scan.text(a, V.verdict(b))),
        O.long(state(s)), False{},
        Equal.cong(Line.Scan, Bool, v => O.long(v),
          Line.scan.text(a, V.verdict(b)), state(s),
          Equal.sym(Line.Scan, state(s), Line.scan.text(a, V.verdict(b)), et)),
        en) : {O.long(Line.scan.text(a, V.verdict(b))) == False{} : Bool}}
      %Equal.sym(Line.Scan, state(s), Line.scan.text(a, V.verdict(b)), et)
        : {C.line(Http.hex.well(Http.chunks.token(b)), b, a,
            v => C.read(g, v)) == reads(_, data(s)) : C.Read}
      %Equal.sym(String, data(s), Line.scan.data(a, V.verdict(b)), ed)
        : {C.line(Http.hex.well(Http.chunks.token(b)), b, a,
            v => C.read(g, v))
          == reads(Line.scan.text(a, V.verdict(b)), _) : C.Read}
      over.read(b, a, g, el2, ih, Nat.is_lt(65534n, String.length(b)), ev)

# LAW: a chunked body reads as the state the machine stops in says
law read:
  for f: Nat
  Walk(f)

def read(f):
  match f:
    case 0n:
      +s => +e => +_el => M1.eq.bit.absurd(&2,
        {C.read(0n, Http.divide(s, "\r\n")) == reads(state(s), data(s))
          : C.Read},
        Equal.trans(Bool, False{}, Nat.is_lt(String.length(s), 0n), True{},
          Equal.sym(Bool, Nat.is_lt(String.length(s), 0n), False{},
            D.below(String.length(s))), e))
    case 1n+ +g:
      +s => +e => +el => cut.read(Http.divide(s, "\r\n"), s, g, {==},
        Shorter.weaken(String.length(s), 1n+g, e), el, read(g))
