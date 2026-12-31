# step.lines.long finds a line past its limit exactly where the machine stops
# Long
import Base
import ../../src/http.bend as Http
import ../../src/step.bend as Step
import ../../src/chunkline.bend as Line
import ../../laws/OneOctetPerChar.bend as L1
import ../ResponseCompleteByFraming.bend as Framing
import ./BaseEqualities.bend as M1
import ./NatOrder.bend as M3
import ./NumberOrder.bend as Num
import ./LoopsAreWalks.bend as L
import ./CutBackTogether.bend as Cut
import ./OctetLength.bend as Len
import ./ChunkLineRun.bend as Run
import ./ChunkLineVerdict.bend as V
import ./ChunkTrailer.bend as T
import ./ChunkCuts.bend as Cuts
import ./ChunkOpenLine.bend as O
import ./ChunkLineWhole.bend as Whole
import ./ChunkCount.bend as Count
import ./ChunkData.bend as D
import ./ChunkSplit.bend as Split
import ./ChunkPlain.bend as Plain
import ./ChunkShorter.bend as Shorter

def start() -> Line.Scan:
  Line.scan.start()

# Long, as the machine has it for a text
def long(s: String) -> Bool:
  O.long(Line.scan.text(s, start()))

# the machine over a whole line is the machine after its verdict
law after:
  for +b: String
  for +a: String
  for +ep: {Run.plain(b) == True{} : Bool}
  {Line.scan.text(Whole.lf(b, a), start())
    == Line.scan.text(a, V.verdict(b)) : Line.Scan}

def after(b, a, ep):
  Equal.trans(Line.Scan, Line.scan.text(Whole.lf(b, a), start()),
    Line.scan.text(a, Whole.left(b)), Line.scan.text(a, V.verdict(b)),
    Whole.text(b, a, ep),
    Equal.cong(Line.Scan, Line.Scan, s => Line.scan.text(a, s),
      Whole.left(b), V.verdict(b), V.line(b)))

# has, as the lengths say
law has:
  for +s: String
  for +n: Nat
  {Http.octs.has(s, n) == Bool.not(Nat.is_lt(String.length(s), n)) : Bool}

def has(s, n):
  %L1.octs_len(s)
    : {Http.octs.has(s, n) == Bool.not(Nat.is_lt(_, n)) : Bool}
  Framing.has_len(s, n)

law not.lt:
  for k: Nat
  for n: Nat
  {Bool.not(Nat.is_lt(n, k)) == Nat.is_le(k, n) : Bool}

def not.lt(k, n):
  match k n:
    case 0n 0n:
      {==}
    case 0n 1n+_q:
      {==}
    case 1n+_p 0n:
      {==}
    case 1n+p 1n+q:
      not.lt(p, q)

law has.le:
  for +s: String
  for +n: Nat
  {Http.octs.has(s, n) == Nat.is_le(n, String.length(s)) : Bool}

def has.le(s, n):
  Equal.trans(Bool, Http.octs.has(s, n),
    Bool.not(Nat.is_lt(String.length(s), n)),
    Nat.is_le(n, String.length(s)), has(s, n), not.lt(n, String.length(s)))

# a size line with no end
law open.line:
  for +s: String
  for +ep: {Run.plain(s) == True{} : Bool}
  {Http.octs.has(s, 65536n) == long(s) : Bool}

def open.line(s, ep):
  Equal.trans(Bool, Http.octs.has(s, 65536n),
    Nat.is_le(65536n, String.length(s)), long(s), has.le(s, 65536n),
    Equal.sym(Bool, long(s), Nat.is_le(65536n, String.length(s)),
      Count.line(s, start(), 0n, O.start.ok(s), ep, {==}, {==})))

# --- the trailer section ---

# where today's cut of a text at a blank line has it
def place(c: Http.Cut) -> Maybe<&2, Nat>:
  match c:
    case Http.NoCut{}:
      None{}
    case Http.Cut{b, _a}:
      Some{String.length(b)}

law place.push:
  for c: Http.Cut
  for h: Char
  {place(Http.divide.push(h, c)) == T.later(place(c)) : Maybe<&2, Nat>}

def place.push(c, h):
  match c:
    case Http.NoCut{}:
      {==}
    case Http.Cut{_b, _a}:
      {==}

law place.step:
  for here: Bool
  for +c: Char
  for +t: String
  for +ih: {Cuts.at(t)
    == place(Http.divide.go(t, "\r\n\r\n", 4n)) : Maybe<&2, Nat>}
  {Cuts.at.on(here, _u => Cuts.at(t))
    == place(Http.divide.step(here, c, t, 4n,
      _u => Http.divide.go(t, "\r\n\r\n", 4n))) : Maybe<&2, Nat>}

def place.step(here, c, t, ih):
  match here:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Maybe<&2, Nat>, T.later(Cuts.at(t)),
        T.later(place(Http.divide.go(t, "\r\n\r\n", 4n))),
        place(Http.divide.push(c, Http.divide.go(t, "\r\n\r\n", 4n))),
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, m => T.later(m),
          Cuts.at(t), place(Http.divide.go(t, "\r\n\r\n", 4n)), ih),
        Equal.sym(Maybe<&2, Nat>,
          place(Http.divide.push(c, Http.divide.go(t, "\r\n\r\n", 4n))),
          T.later(place(Http.divide.go(t, "\r\n\r\n", 4n))),
          place.push(Http.divide.go(t, "\r\n\r\n", 4n), c)))

law place.go:
  for s: String
  {Cuts.at(s) == place(Http.divide.go(s, "\r\n\r\n", 4n)) : Maybe<&2, Nat>}

def place.go(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      place.step(String.starts_with(SCon{c, t}, "\r\n\r\n"), c, t, place.go(t))

law place.is:
  for +s: String
  {Cuts.at(s) == place(Http.divide(s, "\r\n\r\n")) : Maybe<&2, Nat>}

def place.is(s):
  %Equal.sym(Http.Cut, Http.divide(s, "\r\n\r\n"),
    Http.divide.go(s, "\r\n\r\n", 4n), L.divide(s, "\r\n\r\n"))
    : {Cuts.at(s) == place(_) : Maybe<&2, Nat>}
  place.go(s)

# whether what the machine found is past the limit
def past(m: Maybe<&2, Nat>, +total: Nat, len: Nat) -> Bool:
  match m:
    case Some{j}:
      Nat.is_lt(65536n, Nat.add(1n+total, j))
    case None{}:
      Nat.is_le(65536n, Nat.add(total, len))

law long.finished:
  for over: Bool
  for +clean: Bool
  {O.long(T.finished(over, clean)) == over : Bool}

def long.finished(over, clean):
  match over:
    case True{}:
      {==}
    case False{}:
      {==}

law long.going:
  for over: Bool
  for +k: Nat
  for +total: Nat
  for +run: Nat
  {O.long(T.going(over, k, total, run)) == over : Bool}

def long.going(over, k, total, run):
  match over:
    case True{}:
      {==}
    case False{}:
      {==}

law long.said:
  for m: Maybe<&2, Nat>
  for +k: Nat
  for +total: Nat
  for +run: Nat
  for +len: Nat
  {O.long(T.said(m, k, total, run, len)) == past(m, total, len) : Bool}

def long.said(m, k, total, run, len):
  match m:
    case Some{+j}:
      long.finished(Nat.is_lt(65536n, Nat.add(1n+total, j)),
        Nat.is_eq(Nat.add(run, j), 1n))
    case None{}:
      long.going(Nat.is_le(65536n, Nat.add(total, len)), k,
        Nat.add(total, len), Nat.add(run, len))

def some(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_k}:
      True{}

def value(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{k}:
      k

law plus.four:
  for k: Nat
  {Nat.add(k, 4n) == 4n+k : Nat}

def plus.four(k):
  match k:
    case 0n:
      {==}
    case 1n+m:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(m, 4n), 4n+m, plus.four(m))

# the arithmetic of the two counts
law count.four:
  for +total: Nat
  for +k: Nat
  {Nat.add(total, Nat.add(k, 4n)) == Nat.add(1n+total, 3n+k) : Nat}

def count.four(total, k):
  %Equal.sym(Nat, Nat.add(k, 4n), 4n+k, plus.four(k))
    : {Nat.add(total, _) == Nat.add(1n+total, 3n+k) : Nat}
  %Equal.sym(Nat, Nat.add(total, 4n+k), 1n+Nat.add(total, 3n+k),
    M3.add_succ(total, 3n+k))
    : {_ == 1n+Nat.add(total, 3n+k) : Nat}
  {==}

law count.two:
  for +total: Nat
  {Nat.add(total, 2n) == Nat.add(1n+total, 1n) : Nat}

def count.two(total):
  M3.add_succ(total, 1n)

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def pred.two(n: Nat) -> Nat:
  pred(pred(n))

# the machine's finding against today's cut of what follows the last line
law trailer.none:
  for m: Maybe<&2, Nat>
  for x: Maybe<&2, Nat>
  for e: {Cuts.from(T.later(T.later(m))) == T.more(2n, x) : Maybe<&2, Nat>}
  for em: {m == None{} : Maybe<&2, Nat>}
  {x == None{} : Maybe<&2, Nat>}

def trailer.none(m, x, e, em):
  match m x:
    case None{} None{}:
      {==}
    case None{} Some{+j}:
      M1.eq.bit.absurd(&2, {Some{j} == None{} : Maybe<&2, Nat>},
        Equal.cong(Maybe<&2, Nat>, Bool, v => some(v), None{},
          T.more(2n, Some{j}), e))
    case Some{+i} _:
      M1.eq.bit.absurd(&2, {x == None{} : Maybe<&2, Nat>},
        Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Nat>, Bool,
          v => some(v), Some{i}, None{}, em)))

law trailer.some:
  for x: Maybe<&2, Nat>
  for +k: Nat
  for e: {Cuts.from(T.later(T.later(Some{k}))) == T.more(2n, x)
    : Maybe<&2, Nat>}
  {x == Some{3n+k} : Maybe<&2, Nat>}

def trailer.some(x, k, e):
  match x:
    case None{}:
      M1.eq.bit.absurd(&2, {None{} == Some{3n+k} : Maybe<&2, Nat>},
        Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Nat>, Bool,
          v => some(v), Some{5n+k}, None{}, e)))
    case Some{+j}:
      Equal.cong(Nat, Maybe<&2, Nat>, v => Some{v}, j, 3n+k,
        Equal.sym(Nat, 3n+k, j, Equal.cong(Nat, Nat, v => pred.two(v), 5n+k,
          2n+j, Equal.cong(Maybe<&2, Nat>, Nat, v => value(v), Some{5n+k},
            Some{2n+j}, e))))

law trailer.cut:
  for c: Http.Cut
  for +x: Maybe<&2, Nat>
  for +m: Maybe<&2, Nat>
  for +s: String
  for +total: Nat
  for +len: Nat
  for +em: {m == place(c) : Maybe<&2, Nat>}
  for +e: {Cuts.from(T.later(T.later(m))) == T.more(2n, x) : Maybe<&2, Nat>}
  for +es: {String.length(s) == Nat.add(total, len) : Nat}
  {past(x, total, len) == Step.step.lines.trailer(total, s, c) : Bool}

def trailer.cut(c, x, m, s, total, len, em, e, es):
  match c:
    case Http.NoCut{}:
      %Equal.sym(Maybe<&2, Nat>, x, None{}, trailer.none(m, x, e, em))
        : {past(_, total, len) == Http.octs.has(s, 65536n) : Bool}
      %Equal.sym(Bool, Http.octs.has(s, 65536n),
        Nat.is_le(65536n, String.length(s)), has.le(s, 65536n))
        : {Nat.is_le(65536n, Nat.add(total, len)) == _ : Bool}
      %Equal.sym(Nat, String.length(s), Nat.add(total, len), es)
        : {Nat.is_le(65536n, Nat.add(total, len)) == Nat.is_le(65536n, _)
          : Bool}
      {==}
    case Http.Cut{+b, _a}:
      +k = String.length(b)
      %Equal.sym(Maybe<&2, Nat>, x, Some{3n+k},
        trailer.some(x, k, Equal.trans(Maybe<&2, Nat>,
          Cuts.from(T.later(T.later(Some{k}))),
          Cuts.from(T.later(T.later(m))), T.more(2n, x),
          Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>,
            v => Cuts.from(T.later(T.later(v))), Some{k}, m,
            Equal.sym(Maybe<&2, Nat>, m, Some{k}, em)), e)))
        : {past(_, total, len)
          == Nat.is_lt(65536n, Nat.add(total, Nat.add(k, 4n))) : Bool}
      %Equal.sym(Nat, Nat.add(total, Nat.add(k, 4n)), Nat.add(1n+total, 3n+k),
        count.four(total, k))
        : {past(Some{3n+k}, total, len) == Nat.is_lt(65536n, _) : Bool}
      {==}

law trailer.blank:
  for +a: String
  for +s: String
  for +total: Nat
  for +es: {String.length(s) == Nat.add(total, String.length(a)) : Nat}
  for blank: Bool
  for +eb: {blank == Split.crlf(a) : Bool}
  {past(T.ends(a, 2n), total, String.length(a))
    == Step.step.lines.last(total, s, a, blank) : Bool}

def trailer.blank(a, s, total, es, blank, eb):
  match blank:
    case True{}:
      +w = String.drop(a, 2n)
      +ea = {Split.starts.crlf(a, Equal.sym(Bool, True{}, Split.crlf(a), eb))
        : {SCon{'\r', SCon{'\n', w}} == a : String}}
      %ea : {past(T.ends(_, 2n), total, String.length(_))
        == Nat.is_lt(65536n, Nat.add(total, 2n)) : Bool}
      %Equal.sym(Nat, Nat.add(total, 2n), Nat.add(1n+total, 1n),
        count.two(total))
        : {Nat.is_lt(65536n, Nat.add(1n+total, 1n))
          == Nat.is_lt(65536n, _) : Bool}
      {==}
    case False{}:
      +m = Cuts.at(a)
      +er = {Equal.sym(Bool, False{}, Split.crlf(a), eb)
        : {Split.crlf(a) == False{} : Bool}}
      +ec = {Equal.cong(Bool, Maybe<&2, Nat>,
        v => Cuts.at.on(v, _u => Cuts.at(SCon{'\n', a})), Split.crlf(a),
        False{}, er)
        : {Cuts.at(SCon{'\r', SCon{'\n', a}}) == T.later(T.later(m))
          : Maybe<&2, Nat>}}
      trailer.cut(Http.divide(a, "\r\n\r\n"), T.ends(a, 2n), m, s, total,
        String.length(a), place.is(a),
        Equal.trans(Maybe<&2, Nat>, Cuts.from(T.later(T.later(m))),
          Cuts.from(Cuts.at(SCon{'\r', SCon{'\n', a}})),
          T.more(2n, T.ends(a, 2n)),
          Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => Cuts.from(v),
            T.later(T.later(m)), Cuts.at(SCon{'\r', SCon{'\n', a}}),
            Equal.sym(Maybe<&2, Nat>, Cuts.at(SCon{'\r', SCon{'\n', a}}),
              T.later(T.later(m)), ec)),
          Cuts.find.lf2(a)), es)
law trailer:
  for +a: String
  for +s: String
  for +total: Nat
  for +et: {False{} == Nat.is_le(65536n, total) : Bool}
  for +es: {String.length(s) == Nat.add(total, String.length(a)) : Nat}
  for blank: Bool
  for +eb: {blank == Split.crlf(a) : Bool}
  {O.long(Line.scan.text(a, Line.Trail{2n, total, 0n}))
    == Step.step.lines.last(total, s, a, blank) : Bool}

def trailer(a, s, total, et, es, blank, eb):
  +x = T.ends(a, 2n)
  +len = String.length(a)
  %Equal.sym(Line.Scan, Line.scan.text(a, Line.Trail{2n, total, 0n}),
    T.said(x, T.last(a, 2n), total, 0n, len),
    T.run(a, 2n, total, 0n, et))
    : {O.long(_) == Step.step.lines.last(total, s, a, blank) : Bool}
  %Equal.sym(Bool, O.long(T.said(x, T.last(a, 2n), total, 0n, len)),
    past(x, total, len), long.said(x, T.last(a, 2n), total, 0n, len))
    : {_ == Step.step.lines.last(total, s, a, blank) : Bool}
  trailer.blank(a, s, total, es, blank, eb)


# --- chunk by chunk ---

# a state the reading stops short in is not Long
law short.long:
  for s: Line.Scan
  for e: {D.short(s) == True{} : Bool}
  {False{} == O.long(s) : Bool}

def short.long(s, e):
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
      M1.eq.bit.absurd(&2, {False{} == False{} : Bool}, e)
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, {False{} == False{} : Bool}, e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {False{} == False{} : Bool}, e)
    case Line.Long{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, e)

# a section already past the limit is past it for today's cut too
law last.past:
  for +a: String
  for +s: String
  for +total: Nat
  for +et: {Nat.is_le(65536n, total) == True{} : Bool}
  for +es: {String.length(s) == Nat.add(total, String.length(a)) : Nat}
  for blank: Bool
  {Step.step.lines.last(total, s, a, blank) == True{} : Bool}

law lt.add:
  for +total: Nat
  for +j: Nat
  for e: {Nat.is_le(65536n, total) == True{} : Bool}
  {Nat.is_lt(65536n, Nat.add(total, 1n+j)) == True{} : Bool}

def lt.add(total, j, e):
  %Equal.sym(Nat, Nat.add(total, 1n+j), 1n+Nat.add(total, j),
    M3.add_succ(total, j))
    : {Nat.is_lt(65536n, _) == True{} : Bool}
  T.lt_of_le(65536n, Nat.add(total, j), T.over_le(65536n, total, j, e))

law cut.past:
  for c: Http.Cut
  for +s: String
  for +total: Nat
  for +len: Nat
  for +et: {Nat.is_le(65536n, total) == True{} : Bool}
  for +es: {String.length(s) == Nat.add(total, len) : Nat}
  {Step.step.lines.trailer(total, s, c) == True{} : Bool}

def cut.past(c, s, total, len, et, es):
  match c:
    case Http.NoCut{}:
      %Equal.sym(Bool, Http.octs.has(s, 65536n),
        Nat.is_le(65536n, String.length(s)), has.le(s, 65536n))
        : {_ == True{} : Bool}
      %Equal.sym(Nat, String.length(s), Nat.add(total, len), es)
        : {Nat.is_le(65536n, _) == True{} : Bool}
      T.over_le(65536n, total, len, et)
    case Http.Cut{+b, _a}:
      +k = String.length(b)
      %Equal.sym(Nat, Nat.add(k, 4n), 4n+k, plus.four(k))
        : {Nat.is_lt(65536n, Nat.add(total, _)) == True{} : Bool}
      lt.add(total, 3n+k, et)

def last.past(a, s, total, et, es, blank):
  match blank:
    case True{}:
      lt.add(total, 1n, et)
    case False{}:
      cut.past(Http.divide(a, "\r\n\r\n"), s, total, String.length(a), et, es)

# the last chunk
law zero.long:
  for +a: String
  for +s: String
  for +total: Nat
  for +es: {String.length(s) == Nat.add(total, String.length(a)) : Nat}
  for over: Bool
  for +eo: {over == Nat.is_le(65536n, total) : Bool}
  {Step.step.lines.last(total, s, a, Split.crlf(a))
    == O.long(Line.scan.text(a, Line.scan.going(over, 2n, total, 0n))) : Bool}

def zero.long(a, s, total, es, over, eo):
  match over:
    case True{}:
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.Long{}), Line.Long{},
        T.stuck.long(a))
        : {Step.step.lines.last(total, s, a, Split.crlf(a)) == O.long(_)
          : Bool}
      last.past(a, s, total, Equal.sym(Bool, True{},
        Nat.is_le(65536n, total), eo), es, Split.crlf(a))
    case False{}:
      Equal.sym(Bool, O.long(Line.scan.text(a, Line.Trail{2n, total, 0n})),
        Step.step.lines.last(total, s, a, Split.crlf(a)),
        trailer(a, s, total, eo, es, Split.crlf(a), {==}))

# the recursion's claim, for the fuel `g`
def Walk(g: Nat) -> Type:
  @+s: String -> @+e: {Nat.is_lt(String.length(s), g) == True{} : Bool} ->
    {Step.step.lines.long(g, s) == long(s) : Bool}

# a chunk of one octet or more, after its size line
law data.long:
  for +b: String
  for +a: String
  for +s: String
  for +m: Nat
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for ready: Bool
  for +er: {ready == Split.crlf(String.drop(a, 1n+m)) : Bool}
  {Step.step.lines.data(a, 1n+m, ready,
      t => Step.step.lines.long(g, t))
    == O.long(Line.scan.text(a, Line.Octets{1n+m})) : Bool}

def data.long(b, a, s, m, g, el, ih, ready, er):
  match ready:
    case False{}:
      short.long(Line.scan.text(a, Line.Octets{1n+m}),
        Split.stops.short(a, m, Equal.sym(Bool, False{},
          Split.crlf(String.drop(a, 1n+m)), er),
          Nat.is_lt(String.length(a), 1n+m), {==}))
    case True{}:
      +x = String.take(a, 1n+m)
      +w = String.drop(a, Nat.add(1n+m, 2n))
      +e = {Equal.sym(Bool, True{}, Split.crlf(String.drop(a, 1n+m)), er)
        : {Split.crlf(String.drop(a, 1n+m)) == True{} : Bool}}
      +ea = {Split.parts(a, 1n+m, e)
        : {a == x ++ SCon{'\r', SCon{'\n', w}} : String}}
      %Equal.sym(String, Http.octs.drop(a, Nat.add(1n+m, 2n)), w,
        L1.octs_drop(a, Nat.add(1n+m, 2n)))
        : {Step.step.lines.long(g, _)
          == O.long(Line.scan.text(a, Line.Octets{1n+m})) : Bool}
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}),
        Line.scan.text(w, start()),
        Equal.trans(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}),
          Line.scan.text(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m}),
          Line.scan.text(w, start()),
          Equal.cong(String, Line.Scan,
            v => Line.scan.text(v, Line.Octets{1n+m}), a,
            x ++ SCon{'\r', SCon{'\n', w}}, ea),
          Split.ready.text(x, w, m, Split.size(a, m, e))))
        : {Step.step.lines.long(g, w) == O.long(_) : Bool}
      ih(w, Shorter.next(b, a, Nat.add(1n+m, 2n), g, el))

# a chunk of a size that is not 0
law some.long:
  for +b: String
  for +a: String
  for +s: String
  for n: Nat
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for ez: {False{} == Nat.is_eq(n, 0n) : Bool}
  {Step.step.lines.data(a, n, Http.chunks.ready(a, n),
      t => Step.step.lines.long(g, t))
    == O.long(Line.scan.text(a, Line.Octets{n})) : Bool}

def some.long(b, a, s, n, g, el, ih, ez):
  match n:
    case 0n:
      M1.eq.bit.absurd(&2, {Step.step.lines.data(a, 0n,
          Http.chunks.ready(a, 0n), t => Step.step.lines.long(g, t))
        == O.long(Line.scan.text(a, Line.Octets{0n})) : Bool}, ez)
    case 1n+ +m:
      %Equal.sym(Bool, Http.chunks.ready(a, 1n+m),
        Split.crlf(String.drop(a, 1n+m)), Split.ready.is(a, 1n+m))
        : {Step.step.lines.data(a, 1n+m, _,
            t => Step.step.lines.long(g, t))
          == O.long(Line.scan.text(a, Line.Octets{1n+m})) : Bool}
      data.long(b, a, s, m, g, el, ih, Split.crlf(String.drop(a, 1n+m)),
        {==})

law size.long:
  for +b: String
  for +a: String
  for +s: String
  for +n: Nat
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for +es: {String.length(s) == Nat.add(2n+String.length(b), String.length(a))
    : Nat}
  for ih: Walk(g)
  for zero: Bool
  for +ez: {zero == Nat.is_eq(n, 0n) : Bool}
  {Step.step.lines.size(s, 2n+String.length(b), a, n, zero,
      t => Step.step.lines.long(g, t))
    == O.long(Line.scan.text(a, V.sized(zero, n, String.length(b)))) : Bool}

def size.long(b, a, s, n, g, el, es, ih, zero, ez):
  match zero:
    case True{}:
      zero.long(a, s, 2n+String.length(b), es,
        Nat.is_le(65536n, 2n+String.length(b)), {==})
    case False{}:
      some.long(b, a, s, n, g, el, ih, ez)

# a size line that has ended and is within its limit
law hex.long:
  for +b: String
  for +a: String
  for +s: String
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for +es: {String.length(s) == Nat.add(2n+String.length(b), String.length(a))
    : Nat}
  for ih: Walk(g)
  for well: Bool
  {Step.step.lines.hex(s, b, a, well, t => Step.step.lines.long(g, t))
    == O.long(Line.scan.text(a, V.judged(well, Http.hexlen(b),
      String.length(b)))) : Bool}

def hex.long(b, a, s, g, el, es, ih, well):
  match well:
    case False{}:
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.BadSize{}), Line.BadSize{},
        T.stuck.bad(a))
        : {False{} == O.long(_) : Bool}
      {==}
    case True{}:
      +n = Http.hexlen(b)
      %Equal.sym(Nat, Nat.add(String.length(b), 2n), 2n+String.length(b),
        Split.plus.two(String.length(b)))
        : {Step.step.lines.size(s, _, a, n, Nat.is_eq(n, 0n),
            t => Step.step.lines.long(g, t))
          == O.long(Line.scan.text(a, V.sized(Nat.is_eq(n, 0n), n,
            String.length(b)))) : Bool}
      size.long(b, a, s, n, g, el, es, ih, Nat.is_eq(n, 0n), {==})

law head.long:
  for +b: String
  for +a: String
  for +s: String
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for +es: {String.length(s) == Nat.add(2n+String.length(b), String.length(a))
    : Nat}
  for ih: Walk(g)
  for over: Bool
  {Step.step.lines.head(s, b, a, over, t => Step.step.lines.long(g, t))
    == O.long(Line.scan.text(a, V.held(over,
      V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
        String.length(b))))) : Bool}

def head.long(b, a, s, g, el, es, ih, over):
  match over:
    case True{}:
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.Long{}), Line.Long{},
        T.stuck.long(a))
        : {True{} == O.long(_) : Bool}
      {==}
    case False{}:
      hex.long(b, a, s, g, el, es, ih, Http.hex.well(Http.chunks.token(b)))

def plain.of(
  c: Http.Cut,
  +s: String,
  ec: {c == Http.divide(s, "\r\n") : Http.Cut}
) -> {Run.plain(Plain.before(c, s)) == True{} : Bool}:
  %Equal.sym(Http.Cut, c, Http.divide(s, "\r\n"), ec)
    : {Run.plain(Plain.before(_, s)) == True{} : Bool}
  Plain.cut(s)

law move:
  for x: Nat
  for +y: Nat
  {Nat.add(x, 2n+y) == 2n+Nat.add(x, y) : Nat}

def move(x, y):
  match x:
    case 0n:
      {==}
    case 1n+m:
      Equal.cong(Nat, Nat, v => 1n+v, Nat.add(m, 2n+y), 2n+Nat.add(m, y),
        move(m, y))

# the length of a line and what follows, counted as the walk counts it
law twice:
  for +b: String
  for +a: String
  {String.length(Whole.lf(b, a))
    == Nat.add(2n+String.length(b), String.length(a)) : Nat}

def twice(b, a):
  Equal.trans(Nat, String.length(Whole.lf(b, a)),
    Nat.add(String.length(b), 2n+String.length(a)),
    Nat.add(2n+String.length(b), String.length(a)), Shorter.length.lf(b, a),
    move(String.length(b), String.length(a)))

# the size line at the front, cut or not
law cut.long:
  for c: Http.Cut
  for +s: String
  for +g: Nat
  for +ec: {c == Http.divide(s, "\r\n") : Http.Cut}
  for +el: {Nat.is_lt(String.length(s), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  {Step.step.lines.at(s, c, t => Step.step.lines.long(g, t)) == long(s) : Bool}

def cut.long(c, s, g, ec, el, ih):
  match c:
    case Http.NoCut{}:
      open.line(s, plain.of(Http.NoCut{}, s, ec))
    case Http.Cut{+b, +a}:
      +ep = {plain.of(Http.Cut{b, a}, s, ec)
        : {Run.plain(b) == True{} : Bool}}
      +es = {Cut.whole(s, "\r\n", b, a, ec)
        : {Whole.lf(b, a) == s : String}}
      +el2 = {Equal.trans(Bool,
        Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g),
        Nat.is_lt(String.length(s), 2n+g), True{},
        Equal.cong(String, Bool, v => Nat.is_lt(String.length(v), 2n+g),
          Whole.lf(b, a), s, es), el)
        : {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}}
      +ln = {Equal.trans(Nat, String.length(s),
        String.length(Whole.lf(b, a)),
        Nat.add(2n+String.length(b), String.length(a)),
        Equal.cong(String, Nat, v => String.length(v), s, Whole.lf(b, a),
          Equal.sym(String, Whole.lf(b, a), s, es)),
        twice(b, a))
        : {String.length(s) == Nat.add(2n+String.length(b), String.length(a))
          : Nat}}
      %Equal.sym(Bool, long(s), O.long(Line.scan.text(a, V.verdict(b))),
        Equal.cong(Line.Scan, Bool, v => O.long(v),
          Line.scan.text(s, start()), Line.scan.text(a, V.verdict(b)),
          Equal.trans(Line.Scan, Line.scan.text(s, start()),
            Line.scan.text(Whole.lf(b, a), start()),
            Line.scan.text(a, V.verdict(b)),
            Equal.cong(String, Line.Scan, v => Line.scan.text(v, start()), s,
              Whole.lf(b, a), Equal.sym(String, Whole.lf(b, a), s, es)),
            after(b, a, ep))))
        : {Step.step.lines.head(s, b, a,
            Nat.is_lt(65534n, String.length(b)),
            t => Step.step.lines.long(g, t)) == _ : Bool}
      head.long(b, a, s, g, el2, ln, ih, Nat.is_lt(65534n, String.length(b)))

# LAW: step.lines.long is where the machine stops Long
law lines:
  for f: Nat
  Walk(f)

def lines(f):
  match f:
    case 0n:
      +s => +e => M1.eq.bit.absurd(&2, {False{} == long(s) : Bool},
        Equal.trans(Bool, False{}, Nat.is_lt(String.length(s), 0n), True{},
          Equal.sym(Bool, Nat.is_lt(String.length(s), 0n), False{},
            D.below(String.length(s))), e))
    case 1n+ +g:
      +s => +e => cut.long(Http.divide(s, "\r\n"), s, g, {==},
        Shorter.weaken(String.length(s), 1n+g, e), lines(g))
