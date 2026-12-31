# step.ended says a chunked body has ended exactly where the machine is
# finished or refuses it
import Base
import ../../src/http.bend as Http
import ../../src/chunkline.bend as Line
import ../../laws/OneOctetPerChar.bend as L1
import ./BaseEqualities.bend as M1
import ./CutBackTogether.bend as Cut
import ./WalksOverAppendedText.bend as W
import ./ChunkLineRun.bend as Run
import ./ChunkLineVerdict.bend as V
import ./ChunkTrailer.bend as T
import ./ChunkCuts.bend as Cuts
import ./ChunkOpenLine.bend as O
import ./ChunkLineWhole.bend as Whole
import ./ChunkData.bend as D
import ./ChunkSplit.bend as Split
import ./ChunkShorter.bend as Shorter
import ./ChunkLines.bend as Lines
import ./ChunkRead.bend as R

# the machine will take no more: the body is whole or refused
def over(s: Line.Scan) -> Bool:
  match s:
    case Line.Finished{_clean}:
      True{}
    case Line.BadSize{}:
      True{}
    case _:
      False{}

def some(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_j}:
      True{}

# --- the trailer section ---

law some.later:
  for m: Maybe<&2, Nat>
  {some(m) == some(T.later(m)) : Bool}

def some.later(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law contains.on:
  for +t: String
  for here: Bool
  for +ih: {String.contains(t, "\r\n\r\n") == some(Cuts.at(t)) : Bool}
  {String.contains.if(t, "\r\n\r\n", here)
    == some(Cuts.at.on(here, _u => Cuts.at(t))) : Bool}

def contains.on(t, here, ih):
  match here:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, String.contains(t, "\r\n\r\n"), some(Cuts.at(t)),
        some(T.later(Cuts.at(t))), ih, some.later(Cuts.at(t)))

law contains:
  for s: String
  {String.contains(s, "\r\n\r\n") == some(Cuts.at(s)) : Bool}

def contains(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      +here = String.starts_with(SCon{c, t}, "\r\n\r\n")
      %Equal.sym(Bool, String.contains.at("\r\n\r\n", c, t), here,
        W.contains_at("\r\n\r\n", c, t))
        : {String.contains.if(t, "\r\n\r\n", _)
          == some(Cuts.at.on(here, _u => Cuts.at(t))) : Bool}
      contains.on(t, here, contains(t))

law some.from:
  for m: Maybe<&2, Nat>
  {some(Cuts.from(m)) == some(m) : Bool}

def some.from(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law some.more:
  for m: Maybe<&2, Nat>
  {some(T.more(2n, m)) == some(m) : Bool}

def some.more(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law some.same:
  for m: Maybe<&2, Nat>
  for x: Maybe<&2, Nat>
  for e: {Cuts.from(T.later(T.later(m))) == T.more(2n, x) : Maybe<&2, Nat>}
  {some(m) == some(x) : Bool}

def some.same(m, x, e):
  match m x:
    case None{} None{}:
      {==}
    case Some{_i} Some{_j}:
      {==}
    case None{} Some{+j}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.cong(Maybe<&2, Nat>, Bool, v => some(v), None{},
          T.more(2n, Some{j}), e))
    case Some{+i} None{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Nat>, Bool,
          v => some(v), Some{5n+i}, None{}, e)))

# the section has ended for today where the machine finds its end
law trailer:
  for +a: String
  for blank: Bool
  for +eb: {blank == Split.crlf(a) : Bool}
  {Bool.or(blank, String.contains(a, "\r\n\r\n")) == some(T.ends(a, 2n))
    : Bool}

def trailer(a, blank, eb):
  match blank:
    case True{}:
      +w = String.drop(a, 2n)
      +ea = {Split.starts.crlf(a, Equal.sym(Bool, True{}, Split.crlf(a), eb))
        : {SCon{'\r', SCon{'\n', w}} == a : String}}
      %ea : {True{} == some(T.ends(_, 2n)) : Bool}
      {==}
    case False{}:
      +m = Cuts.at(a)
      +x = T.ends(a, 2n)
      +er = {Equal.sym(Bool, False{}, Split.crlf(a), eb)
        : {Split.crlf(a) == False{} : Bool}}
      +ec = {Equal.cong(Bool, Maybe<&2, Nat>,
        v => Cuts.at.on(v, _u => Cuts.at(SCon{'\n', a})), Split.crlf(a),
        False{}, er)
        : {Cuts.at(SCon{'\r', SCon{'\n', a}}) == T.later(T.later(m))
          : Maybe<&2, Nat>}}
      +eq = {Equal.trans(Maybe<&2, Nat>, Cuts.from(T.later(T.later(m))),
        Cuts.from(Cuts.at(SCon{'\r', SCon{'\n', a}})), T.more(2n, x),
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => Cuts.from(v),
          T.later(T.later(m)), Cuts.at(SCon{'\r', SCon{'\n', a}}),
          Equal.sym(Maybe<&2, Nat>, Cuts.at(SCon{'\r', SCon{'\n', a}}),
            T.later(T.later(m)), ec)),
        Cuts.find.lf2(a))
        : {Cuts.from(T.later(T.later(m))) == T.more(2n, x) : Maybe<&2, Nat>}}
      Equal.trans(Bool, String.contains(a, "\r\n\r\n"), some(m), some(x),
        contains(a), some.same(m, x, eq))

law over.finished:
  for past: Bool
  for +clean: Bool
  for el: {O.long(T.finished(past, clean)) == False{} : Bool}
  {True{} == over(T.finished(past, clean)) : Bool}

def over.finished(past, clean, el):
  match past:
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, el))
    case False{}:
      {==}

law over.going:
  for past: Bool
  for +k: Nat
  for +total: Nat
  for +run: Nat
  {False{} == over(T.going(past, k, total, run)) : Bool}

def over.going(past, k, total, run):
  match past:
    case True{}:
      {==}
    case False{}:
      {==}

# a section found ended and within its limit is finished
law over.said:
  for m: Maybe<&2, Nat>
  for +k: Nat
  for +total: Nat
  for +run: Nat
  for +len: Nat
  for el: {O.long(T.said(m, k, total, run, len)) == False{} : Bool}
  {some(m) == over(T.said(m, k, total, run, len)) : Bool}

def over.said(m, k, total, run, len, el):
  match m:
    case Some{+j}:
      over.finished(Nat.is_lt(65536n, Nat.add(1n+total, j)),
        Nat.is_eq(Nat.add(run, j), 1n), el)
    case None{}:
      over.going(Nat.is_le(65536n, Nat.add(total, len)), k,
        Nat.add(total, len), Nat.add(run, len))

# the last chunk
law zero.ended:
  for +a: String
  for +total: Nat
  for past: Bool
  for +ep: {past == Nat.is_le(65536n, total) : Bool}
  for +en: {O.long(Line.scan.text(a,
      Line.scan.going(past, 2n, total, 0n))) == False{} : Bool}
  {Http.chunks.trailer(a)
    == over(Line.scan.text(a, Line.scan.going(past, 2n, total, 0n))) : Bool}

def zero.ended(a, total, past, ep, en):
  match past:
    case True{}:
      M1.eq.bit.absurd(&2, {Http.chunks.trailer(a)
          == over(Line.scan.text(a, Line.Long{})) : Bool},
        Equal.trans(Bool, False{}, O.long(Line.scan.text(a, Line.Long{})),
          True{}, Equal.sym(Bool, O.long(Line.scan.text(a, Line.Long{})),
            False{}, en),
          Equal.cong(Line.Scan, Bool, v => O.long(v),
            Line.scan.text(a, Line.Long{}), Line.Long{}, T.stuck.long(a))))
    case False{}:
      +x = T.ends(a, 2n)
      +said = T.said(x, T.last(a, 2n), total, 0n, String.length(a))
      +er = {T.run(a, 2n, total, 0n, ep)
        : {Line.scan.text(a, Line.Trail{2n, total, 0n}) == said : Line.Scan}}
      +el = {Equal.trans(Bool, O.long(said),
        O.long(Line.scan.text(a, Line.Trail{2n, total, 0n})), False{},
        Equal.cong(Line.Scan, Bool, v => O.long(v), said,
          Line.scan.text(a, Line.Trail{2n, total, 0n}),
          Equal.sym(Line.Scan, Line.scan.text(a, Line.Trail{2n, total, 0n}),
            said, er)), en) : {O.long(said) == False{} : Bool}}
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.Trail{2n, total, 0n}), said,
        er)
        : {Http.chunks.trailer(a) == over(_) : Bool}
      Equal.trans(Bool, Http.chunks.trailer(a), some(x), over(said),
        trailer(a, Split.crlf(a), {==}),
        over.said(x, T.last(a, 2n), total, 0n, String.length(a), el))

# --- chunk by chunk ---

# a state that stops short has not ended
law over.short:
  for s: Line.Scan
  for e: {D.short(s) == True{} : Bool}
  {False{} == over(s) : Bool}

def over.short(s, e):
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
    case Line.Long{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      {==}
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, e)

def Walk(g: Nat) -> Type:
  @+s: String -> @+e: {Nat.is_lt(String.length(s), g) == True{} : Bool} ->
    @+el: {O.long(R.state(s)) == False{} : Bool} ->
    {Http.chunks.ended(g, Http.divide(s, "\r\n")) == over(R.state(s)) : Bool}

law some.ended:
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
  {Http.chunks.ended.data(a, n, ready, c => Http.chunks.ended(g, c))
    == over(Line.scan.text(a, Line.Octets{n})) : Bool}

def some.ended(b, a, n, g, el, en, ih, ez, ready, er):
  match n ready:
    case 0n _:
      M1.eq.bit.absurd(&2, {Http.chunks.ended.data(a, 0n, ready,
          c => Http.chunks.ended(g, c))
        == over(Line.scan.text(a, Line.Octets{0n})) : Bool}, ez)
    case 1n+ +m False{}:
      over.short(Line.scan.text(a, Line.Octets{1n+m}),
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
        R.state(w),
        Equal.cong(String, Line.Scan,
          v => Line.scan.text(v, Line.Octets{1n+m}), a,
          x ++ SCon{'\r', SCon{'\n', w}}, ea),
        Split.ready.text(x, w, m, es))
        : {Line.scan.text(a, Line.Octets{1n+m}) == R.state(w) : Line.Scan}}
      +ew = {Equal.trans(Bool, O.long(R.state(w)),
        O.long(Line.scan.text(a, Line.Octets{1n+m})), False{},
        Equal.cong(Line.Scan, Bool, v => O.long(v), R.state(w),
          Line.scan.text(a, Line.Octets{1n+m}),
          Equal.sym(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}),
            R.state(w), et)), en) : {O.long(R.state(w)) == False{} : Bool}}
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}), R.state(w),
        et)
        : {Http.chunks.ended(g, Http.divide(
            Http.octs.drop(a, Nat.add(1n+m, 2n)), "\r\n")) == over(_) : Bool}
      %Equal.sym(String, Http.octs.drop(a, Nat.add(1n+m, 2n)), w,
        L1.octs_drop(a, Nat.add(1n+m, 2n)))
        : {Http.chunks.ended(g, Http.divide(_, "\r\n")) == over(R.state(w))
          : Bool}
      ih(w, Shorter.next(b, a, Nat.add(1n+m, 2n), g, el), ew)

law size.ended:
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
  {Http.chunks.ended.size(a, n, zero, c => Http.chunks.ended(g, c))
    == over(Line.scan.text(a, V.sized(zero, n, String.length(b)))) : Bool}

def size.ended(b, a, n, g, el, ih, zero, ez, en):
  match zero:
    case True{}:
      zero.ended(a, 2n+String.length(b),
        Nat.is_le(65536n, 2n+String.length(b)), {==}, en)
    case False{}:
      %Equal.sym(Bool, Http.chunks.ready(a, n), Split.crlf(String.drop(a, n)),
        Split.ready.is(a, n))
        : {Http.chunks.ended.data(a, n, _, c => Http.chunks.ended(g, c))
          == over(Line.scan.text(a, Line.Octets{n})) : Bool}
      some.ended(b, a, n, g, el, en, ih, ez, Split.crlf(String.drop(a, n)),
        {==})

law well.ended:
  for +b: String
  for +a: String
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for well: Bool
  for +en: {O.long(Line.scan.text(a, V.judged(well, Http.hexlen(b),
    String.length(b)))) == False{} : Bool}
  {Http.chunks.ended.hex(b, a, well, c => Http.chunks.ended(g, c))
    == over(Line.scan.text(a, V.judged(well, Http.hexlen(b),
      String.length(b)))) : Bool}

def well.ended(b, a, g, el, ih, well, en):
  match well:
    case False{}:
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.BadSize{}), Line.BadSize{},
        T.stuck.bad(a))
        : {True{} == over(_) : Bool}
      {==}
    case True{}:
      +n = Http.hexlen(b)
      size.ended(b, a, n, g, el, ih, Nat.is_eq(n, 0n), {==}, en)

law over.ended:
  for +b: String
  for +a: String
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for past: Bool
  for +en: {O.long(Line.scan.text(a, V.held(past,
    V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
      String.length(b))))) == False{} : Bool}
  {Http.chunks.ended.hex(b, a, Http.hex.well(Http.chunks.token(b)),
      c => Http.chunks.ended(g, c))
    == over(Line.scan.text(a, V.held(past,
      V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
        String.length(b))))) : Bool}

def over.ended(b, a, g, el, ih, past, en):
  match past:
    case True{}:
      M1.eq.bit.absurd(&2, {Http.chunks.ended.hex(b, a,
          Http.hex.well(Http.chunks.token(b)), c => Http.chunks.ended(g, c))
        == over(Line.scan.text(a, Line.Long{})) : Bool},
        Equal.trans(Bool, False{}, O.long(Line.scan.text(a, Line.Long{})),
          True{}, Equal.sym(Bool, O.long(Line.scan.text(a, Line.Long{})),
            False{}, en),
          Equal.cong(Line.Scan, Bool, v => O.long(v),
            Line.scan.text(a, Line.Long{}), Line.Long{}, T.stuck.long(a))))
    case False{}:
      well.ended(b, a, g, el, ih, Http.hex.well(Http.chunks.token(b)), en)

law cut.ended:
  for c: Http.Cut
  for +s: String
  for +g: Nat
  for +ec: {c == Http.divide(s, "\r\n") : Http.Cut}
  for +el: {Nat.is_lt(String.length(s), 2n+g) == True{} : Bool}
  for +en: {O.long(R.state(s)) == False{} : Bool}
  for ih: Walk(g)
  {Http.chunks.ended(1n+g, c) == over(R.state(s)) : Bool}

def cut.ended(c, s, g, ec, el, en, ih):
  match c:
    case Http.NoCut{}:
      +ep = {Lines.plain.of(Http.NoCut{}, s, ec)
        : {Run.plain(s) == True{} : Bool}}
      over.short(R.state(s), R.line.short(R.state(s),
        O.line(s, R.start(), {==}, ep), en))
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
      +et = {Equal.trans(Line.Scan, R.state(s), R.state(Whole.lf(b, a)),
        Line.scan.text(a, V.verdict(b)),
        Equal.cong(String, Line.Scan, v => R.state(v), s, Whole.lf(b, a),
          Equal.sym(String, Whole.lf(b, a), s, es)),
        Lines.after(b, a, ep))
        : {R.state(s) == Line.scan.text(a, V.verdict(b)) : Line.Scan}}
      +ev = {Equal.trans(Bool, O.long(Line.scan.text(a, V.verdict(b))),
        O.long(R.state(s)), False{},
        Equal.cong(Line.Scan, Bool, v => O.long(v),
          Line.scan.text(a, V.verdict(b)), R.state(s),
          Equal.sym(Line.Scan, R.state(s), Line.scan.text(a, V.verdict(b)),
            et)), en)
        : {O.long(Line.scan.text(a, V.verdict(b))) == False{} : Bool}}
      %Equal.sym(Line.Scan, R.state(s), Line.scan.text(a, V.verdict(b)), et)
        : {Http.chunks.ended.hex(b, a, Http.hex.well(Http.chunks.token(b)),
            v => Http.chunks.ended(g, v)) == over(_) : Bool}
      over.ended(b, a, g, el2, ih, Nat.is_lt(65534n, String.length(b)), ev)

# LAW: a chunked body has ended where the machine is finished or refuses it
law ended:
  for f: Nat
  Walk(f)

def ended(f):
  match f:
    case 0n:
      +s => +e => +_el => M1.eq.bit.absurd(&2,
        {Http.chunks.ended(0n, Http.divide(s, "\r\n")) == over(R.state(s))
          : Bool},
        Equal.trans(Bool, False{}, Nat.is_lt(String.length(s), 0n), True{},
          Equal.sym(Bool, Nat.is_lt(String.length(s), 0n), False{},
            D.below(String.length(s))), e))
    case 1n+ +g:
      +s => +e => +el => cut.ended(Http.divide(s, "\r\n"), s, g, {==},
        Shorter.weaken(String.length(s), 1n+g, e), el, ended(g))
