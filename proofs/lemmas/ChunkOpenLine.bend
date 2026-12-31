# the machine along a size line that has no CR LF: it is in the line at every
# octet, or the line is too long; it keeps no data there, walks every octet,
# and a mark once made stays
import Base
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./ChunkLineRun.bend as Run

def long(s: Line.Scan) -> Bool:
  match s:
    case Line.Long{}:
      True{}
    case _:
      False{}

# a held CR is not followed by the LF of the text
def ok.cr(cr: Bool, t: String) -> Bool:
  Bool.not(Bool.and(cr, String.starts_with(t, "\n")))

# in a size line or past its limit, before a text
def ok(s: Line.Scan, t: String) -> Bool:
  match s:
    case Line.Size{_phase, _n, _digits, _len, cr, _odd}:
      ok.cr(cr, t)
    case Line.Long{}:
      True{}
    case _:
      False{}

# a mark stays, unless the line is too long
def stays(was: Bool, +s: Line.Scan) -> Bool:
  Bool.or(Bool.not(was), Bool.or(long(s), Line.scan.marked(s)))

# the state after an octet keeps both
def Step(was: Bool, s: Line.Scan, t: String) -> Data:
  +Sigma<{ok(s, t) == True{} : Bool}, _ => {stays(was, s) == True{} : Bool}>

law odd.true:
  for o: Bool
  for +x: Bool
  {Bool.or(Bool.not(o), Bool.or(o, x)) == True{} : Bool}

def odd.true(o, x):
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

law self:
  for o: Bool
  {Bool.or(Bool.not(o), o) == True{} : Bool}

def self(o):
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

law held:
  for over: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +t: String
  for e: {Bool.not(String.starts_with(t, "\n")) == True{} : Bool}
  Step(o, Line.scan.within(over,
    Line.Size{p, n, d, len, True{}, o}), t)

def held(over, p, n, d, len, o, t, e):
  match over:
    case True{}:
      ({==}, Run.or_true(Bool.not(o)))
    case False{}:
      (e, self(o))

law char:
  for over: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  for +t: String
  Step(o, Line.scan.within(over, Line.scan.char(p, n, d, len, c, o)), t)

def char(over, p, n, d, len, c, o, t):
  match over:
    case True{}:
      ({==}, Run.or_true(Bool.not(o)))
    case False{}:
      +s = Line.scan.char(p, n, d, len, c, o)
      +w = Run.step(p, n, d, len, c, o)
      %Equal.sym(Line.Scan, s, w, Run.step_is(p, n, d, len, c, o))
        : Step(o, _, t)
      ({==}, odd.true(o, Run.odd.of(s)))

law plain:
  for cr: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  for +t: String
  for +ec: {cr == Char.is_eq(c, '\r') : Bool}
  for +ep: {Run.plain(SCon{c, t}) == True{} : Bool}
  Step(o, Line.scan.plain(cr, p, n, d, len, c, o), t)

def plain(cr, p, n, d, len, c, o, t, ec, ep):
  match cr:
    case True{}:
      held(Nat.is_le(65536n, 1n+len), p, n, d, len, o, t,
        M1.eq.and.left(Bool.not(String.starts_with(t, "\n")), Run.plain(t),
          Equal.trans(Bool,
            Bool.and(Bool.not(Bool.and(True{},
              String.starts_with(t, "\n"))), Run.plain(t)),
            Run.plain(SCon{c, t}), True{},
            Equal.cong(Bool, Bool, x => Bool.and(Bool.not(Bool.and(x,
              String.starts_with(t, "\n"))), Run.plain(t)), True{},
              Char.is_eq(c, '\r'), ec), ep)))
    case False{}:
      char(Nat.is_le(65536n, 1n+len), p, n, d, len, c, o, t)

# a held CR is followed by no LF
law held.lf:
  for +w: String
  for lf: Bool
  for e: {Bool.not(String.starts_with.go.if("", w, lf)) == True{} : Bool}
  {lf == False{} : Bool}

def held.lf(w, lf, e):
  Equal.sym(Bool, False{}, lf, Run.lf_first(w, lf, e))

# a mark that stays from a later one stays from the first
law grow:
  for o: Bool
  for +x: Bool
  for +s: Line.Scan
  for +t: String
  for r: Step(Bool.or(o, x), s, t)
  Step(o, s, t)

def grow(o, x, s, t, r):
  match o:
    case True{}:
      r
    case False{}:
      (a, _b) = r
      (a, {==})

# after a held CR
law after.held:
  for over: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  for +t: String
  for +ep: {Run.plain(SCon{c, t}) == True{} : Bool}
  Step(o, Line.scan.after.cr(Line.scan.within(over,
    Line.scan.char(p, n, d, len, '\r', o)), c), t)

def after.held(over, p, n, d, len, c, o, t, ep):
  match over:
    case True{}:
      ({==}, Run.or_true(Bool.not(o)))
    case False{}:
      +s = Line.scan.char(p, n, d, len, '\r', o)
      +w = Run.step(p, n, d, len, '\r', o)
      %Equal.sym(Line.Scan, s, w, Run.step_is(p, n, d, len, '\r', o))
        : Step(o, Line.scan.after.cr(_, c), t)
      grow(o, Run.odd.of(s), Line.scan.plain(Char.is_eq(c, '\r'),
        Run.phase.of(s), Run.n.of(s), Run.digits.of(s), 1n+len, c,
        Bool.or(o, Run.odd.of(s))), t,
        plain(Char.is_eq(c, '\r'), Run.phase.of(s), Run.n.of(s),
          Run.digits.of(s), 1n+len, c, Bool.or(o, Run.odd.of(s)), t, {==}, ep))

law followed:
  for lf: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  for +t: String
  for e: {lf == False{} : Bool}
  for +ep: {Run.plain(SCon{c, t}) == True{} : Bool}
  Step(o, Line.scan.followed(lf, p, n, d, len, c, o), t)

def followed(lf, p, n, d, len, c, o, t, e, ep):
  match lf:
    case True{}:
      M1.eq.bit.absurd(&2, Step(o, Line.scan.end(p, n, len), t),
        Equal.sym(Bool, True{}, False{}, e))
    case False{}:
      after.held(Nat.is_le(65536n, 1n+len), p, n, d, len, c, o, t, ep)

law size:
  for cr: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  for +t: String
  for e: {ok.cr(cr, SCon{c, t}) == True{} : Bool}
  for +ep: {Run.plain(SCon{c, t}) == True{} : Bool}
  Step(o, Line.scan.size(cr, p, n, d, len, c, o), t)

def size(cr, p, n, d, len, c, o, t, e, ep):
  match cr:
    case False{}:
      plain(Char.is_eq(c, '\r'), p, n, d, len, c, o, t, {==}, ep)
    case True{}:
      followed(Char.is_eq(c, '\n'), p, n, d, len, c, o, t,
        held.lf(t, Char.is_eq(c, '\n'), e), ep)

law octet:
  for s: Line.Scan
  for +c: Char
  for +t: String
  for e: {ok(s, SCon{c, t}) == True{} : Bool}
  for +ep: {Run.plain(SCon{c, t}) == True{} : Bool}
  Step(Line.scan.marked(s), Line.scan.octet(s, c), t)

def octet(s, c, t, e, ep):
  match s:
    case Line.Size{p, n, d, len, cr, o}:
      size(cr, p, n, d, len, c, o, t, e, ep)
    case Line.Long{}:
      ({==}, {==})
    case Line.Octets{_left}:
      M1.eq.bit.absurd(&2, Step(False{}, Line.scan.octet(s, c), t), e)
    case Line.DataCr{}:
      M1.eq.bit.absurd(&2, Step(False{}, Line.scan.octet(s, c), t), e)
    case Line.DataLf{}:
      M1.eq.bit.absurd(&2, Step(False{}, Line.scan.octet(s, c), t), e)
    case Line.Torn{}:
      M1.eq.bit.absurd(&2, Step(False{}, Line.scan.octet(s, c), t), e)
    case Line.Trail{_m, _total, _run}:
      M1.eq.bit.absurd(&2, Step(False{}, Line.scan.octet(s, c), t), e)
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, Step(False{}, Line.scan.octet(s, c), t), e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, Step(False{}, Line.scan.octet(s, c), t), e)
    case Line.Short{}:
      M1.eq.bit.absurd(&2, Step(False{}, Line.scan.octet(s, c), t), e)

# --- the whole of a line ---

law tail:
  for +c: Char
  for +t: String
  for +e: {Run.plain(SCon{c, t}) == True{} : Bool}
  {Run.plain(t) == True{} : Bool}

def tail(c, t, e):
  M1.eq.and.right(Bool.not(Bool.and(Char.is_eq(c, '\r'),
    String.starts_with(t, "\n"))), Run.plain(t), e)

# the state after a line is one of a line
law line:
  for b: String
  for +s: Line.Scan
  for +e: {ok(s, b) == True{} : Bool}
  for +ep: {Run.plain(b) == True{} : Bool}
  {ok(Line.scan.text(b, s), "") == True{} : Bool}

law line.on:
  for +c: Char
  for +t: String
  for +next: Line.Scan
  for +was: Bool
  for r: Step(was, next, t)
  for ih: @+e: {ok(next, t) == True{} : Bool} ->
    {ok(Line.scan.text(t, next), "") == True{} : Bool}
  {ok(Line.scan.text(t, next), "") == True{} : Bool}

def line.on(c, t, next, was, r, ih):
  (e, _s) = r
  ih(e)

def line(b, s, e, ep):
  match b:
    case SNil{}:
      e
    case SCon{+c, +t}:
      line.on(c, t, Line.scan.octet(s, c), Line.scan.marked(s),
        octet(s, c, t, e, ep),
        +e2 => line(t, Line.scan.octet(s, c), e2, tail(c, t, ep)))

law data.on:
  for +s: Line.Scan
  for +c: Char
  for +rest: String
  for +t: String
  for e: {ok(s, t) == True{} : Bool}
  {Line.scan.keeps(s, c, rest) == rest : String}

def data.on(s, c, rest, t, e):
  match s:
    case Line.Octets{_left}:
      M1.eq.bit.absurd(&2, {Line.scan.keeps(s, c, rest) == rest : String}, e)
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.Long{}:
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
    case Line.Short{}:
      {==}

# no data is kept of a line
law data:
  for b: String
  for +s: Line.Scan
  for +e: {ok(s, b) == True{} : Bool}
  for +ep: {Run.plain(b) == True{} : Bool}
  {Line.scan.data(b, s) == "" : String}

law data.step:
  for +s: Line.Scan
  for +c: Char
  for +t: String
  for +was: Bool
  for +e: {ok(s, SCon{c, t}) == True{} : Bool}
  for r: Step(was, Line.scan.octet(s, c), t)
  for ih: @+e: {ok(Line.scan.octet(s, c), t) == True{} : Bool} ->
    {Line.scan.data(t, Line.scan.octet(s, c)) == "" : String}
  {Line.scan.data(SCon{c, t}, s) == "" : String}

def data.step(s, c, t, was, e, r, ih):
  (e2, _s) = r
  Equal.trans(String, Line.scan.data(SCon{c, t}, s),
    Line.scan.data(t, Line.scan.octet(s, c)), "",
    data.on(s, c, Line.scan.data(t, Line.scan.octet(s, c)), SCon{c, t}, e),
    ih(e2))

def data(b, s, e, ep):
  match b:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      data.step(s, c, t, Line.scan.marked(s), e, octet(s, c, t, e, ep),
        +e2 => data(t, Line.scan.octet(s, c), e2, tail(c, t, ep)))

# past its limit a line stays
law stuck:
  for t: String
  {long(Line.scan.text(t, Line.Long{})) == True{} : Bool}

def stuck(t):
  match t:
    case SNil{}:
      {==}
    case SCon{_c, rest}:
      stuck(rest)

# a line that ends within its limit was within it at every octet
law early:
  for +s: Line.Scan
  for +t: String
  for now: Bool
  for +ei: {now == long(s) : Bool}
  for +e: {long(Line.scan.text(t, s)) == False{} : Bool}
  {long(s) == False{} : Bool}

def early(s, t, now, ei, e):
  match s now:
    case _ False{}:
      Equal.sym(Bool, False{}, long(s), ei)
    case Line.Long{} True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.sym(Bool, True{}, False{},
          Equal.trans(Bool, True{}, long(Line.scan.text(t, Line.Long{})),
            False{}, Equal.sym(Bool, long(Line.scan.text(t, Line.Long{})),
              True{}, stuck(t)), e)))
    case Line.Size{_p, _n, _d, _len, _cr, _odd} True{}:
      M1.eq.bit.absurd(&2, {False{} == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, ei))
    case Line.Octets{_left} True{}:
      {==}
    case Line.DataCr{} True{}:
      {==}
    case Line.DataLf{} True{}:
      {==}
    case Line.Torn{} True{}:
      {==}
    case Line.Trail{_m, _total, _run} True{}:
      {==}
    case Line.Finished{_clean} True{}:
      {==}
    case Line.BadSize{} True{}:
      {==}
    case Line.Short{} True{}:
      {==}

law going:
  for +s: Line.Scan
  for +t: String
  for e: {ok(s, t) == True{} : Bool}
  for el: {long(s) == False{} : Bool}
  {Line.scan.stops(s) == False{} : Bool}

def going(s, t, e, el):
  match s:
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.Long{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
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
      {==}
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, e)
    case Line.Short{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, e)

# every octet of a line is walked
law walked:
  for b: String
  for +u: String
  for +s: Line.Scan
  for +e: {ok(s, b) == True{} : Bool}
  for +ep: {Run.plain(b) == True{} : Bool}
  for +el: {long(Line.scan.text(b, s)) == False{} : Bool}
  {Line.scan.walked(b ++ u, s)
    == Nat.add(String.length(b), Line.scan.walked(u, Line.scan.text(b, s)))
    : Nat}

law walked.step:
  for +s: Line.Scan
  for +c: Char
  for +t: String
  for +u: String
  for +was: Bool
  for stop: {Line.scan.stops(s) == False{} : Bool}
  for r: Step(was, Line.scan.octet(s, c), t)
  for ih: @+e: {ok(Line.scan.octet(s, c), t) == True{} : Bool} ->
    {Line.scan.walked(t ++ u, Line.scan.octet(s, c))
      == Nat.add(String.length(t),
        Line.scan.walked(u, Line.scan.text(t, Line.scan.octet(s, c)))) : Nat}
  {Line.scan.walked(SCon{c, t ++ u}, s)
    == Nat.add(String.length(SCon{c, t}),
      Line.scan.walked(u, Line.scan.text(SCon{c, t}, s))) : Nat}

def walked.step(s, c, t, u, was, stop, r, ih):
  (e2, _s) = r
  %Equal.sym(Bool, Line.scan.stops(s), False{}, stop)
    : {Line.scan.walk.on(_,
        _u => 1n+Line.scan.walked(t ++ u, Line.scan.octet(s, c)))
      == Nat.add(String.length(SCon{c, t}),
        Line.scan.walked(u, Line.scan.text(SCon{c, t}, s))) : Nat}
  Equal.cong(Nat, Nat, x => 1n+x,
    Line.scan.walked(t ++ u, Line.scan.octet(s, c)),
    Nat.add(String.length(t),
      Line.scan.walked(u, Line.scan.text(t, Line.scan.octet(s, c)))), ih(e2))

def walked(b, u, s, e, ep, el):
  match b:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      walked.step(s, c, t, u, Line.scan.marked(s),
        going(s, SCon{c, t}, e,
          early(s, SCon{c, t}, long(s), {==}, el)),
        octet(s, c, t, e, ep),
        +e2 => walked(t, u, Line.scan.octet(s, c), e2, tail(c, t, ep), el))

# --- the mark ---

def kept.of(
  was: Bool,
  l: Bool,
  m: Bool,
  e: {Bool.or(Bool.not(was), Bool.or(l, m)) == True{} : Bool},
  ew: {was == True{} : Bool},
  el: {l == False{} : Bool}
) -> {m == True{} : Bool}:
  match was l:
    case True{} False{}:
      e
    case True{} True{}:
      M1.eq.bit.absurd(&2, {m == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, el))
    case False{} _:
      M1.eq.bit.absurd(&2, {m == True{} : Bool}, ew)

law kept:
  for +was: Bool
  for +s: Line.Scan
  for +t: String
  for r: Step(was, s, t)
  for ew: {was == True{} : Bool}
  for el: {long(s) == False{} : Bool}
  {Line.scan.marked(s) == True{} : Bool}

def kept(was, s, t, r, ew, el):
  (_e, m) = r
  kept.of(was, long(s), Line.scan.marked(s), m, ew, el)

# a marked line stays marked
law marked:
  for b: String
  for +s: Line.Scan
  for +e: {ok(s, b) == True{} : Bool}
  for +ep: {Run.plain(b) == True{} : Bool}
  for +em: {Line.scan.marked(s) == True{} : Bool}
  for +el: {long(Line.scan.text(b, s)) == False{} : Bool}
  {Line.scan.marked(Line.scan.text(b, s)) == True{} : Bool}

law marked.step:
  for +c: Char
  for +t: String
  for +next: Line.Scan
  for +was: Bool
  for r: Step(was, next, t)
  for +ew: {was == True{} : Bool}
  for +el: {long(Line.scan.text(t, next)) == False{} : Bool}
  for ih: @+e: {ok(next, t) == True{} : Bool} ->
    @+em: {Line.scan.marked(next) == True{} : Bool} ->
    {Line.scan.marked(Line.scan.text(t, next)) == True{} : Bool}
  {Line.scan.marked(Line.scan.text(t, next)) == True{} : Bool}

def marked.step(c, t, next, was, r, ew, el, ih):
  (+e2, m) = r
  ih(e2, kept.of(was, long(next), Line.scan.marked(next), m, ew,
    early(next, t, long(next), {==}, el)))

def marked(b, s, e, ep, em, el):
  match b:
    case SNil{}:
      em
    case SCon{+c, +t}:
      marked.step(c, t, Line.scan.octet(s, c), Line.scan.marked(s),
        octet(s, c, t, e, ep), em, el,
        +e2 => +em2 => marked(t, Line.scan.octet(s, c), e2, tail(c, t, ep), em2,
          el))

# whether no state of a line was marked is whether its last is not
law unmarked:
  for b: String
  for +s: Line.Scan
  for +e: {ok(s, b) == True{} : Bool}
  for +ep: {Run.plain(b) == True{} : Bool}
  for +em: {Line.scan.marked(s) == False{} : Bool}
  for +el: {long(Line.scan.text(b, s)) == False{} : Bool}
  {Line.scan.unmarked(b, s)
    == Bool.not(Line.scan.marked(Line.scan.text(b, s))) : Bool}

law unmarked.step:
  for +c: Char
  for +t: String
  for +next: Line.Scan
  for +was: Bool
  for r: Step(was, next, t)
  for +ep: {Run.plain(t) == True{} : Bool}
  for +el: {long(Line.scan.text(t, next)) == False{} : Bool}
  for now: Bool
  for +ei: {now == Line.scan.marked(next) : Bool}
  for ih: @+e: {ok(next, t) == True{} : Bool} ->
    @+em: {Line.scan.marked(next) == False{} : Bool} ->
    {Line.scan.unmarked(t, next)
      == Bool.not(Line.scan.marked(Line.scan.text(t, next))) : Bool}
  {Bool.and(Bool.not(now), Line.scan.unmarked(t, next))
    == Bool.not(Line.scan.marked(Line.scan.text(t, next))) : Bool}

def unmarked.step(c, t, next, was, r, ep, el, now, ei, ih):
  (+e2, _m) = r
  match now:
    case True{}:
      %Equal.sym(Bool, Line.scan.marked(Line.scan.text(t, next)), True{},
        marked(t, next, e2, ep, Equal.sym(Bool, True{},
          Line.scan.marked(next), ei), el))
        : {False{} == Bool.not(_) : Bool}
      {==}
    case False{}:
      ih(e2, Equal.sym(Bool, False{}, Line.scan.marked(next), ei))

def unmarked(b, s, e, ep, em, el):
  match b:
    case SNil{}:
      %Equal.sym(Bool, Line.scan.marked(s), False{}, em)
        : {True{} == Bool.not(_) : Bool}
      {==}
    case SCon{+c, +t}:
      +next = Line.scan.octet(s, c)
      unmarked.step(c, t, next, Line.scan.marked(s), octet(s, c, t, e, ep),
        tail(c, t, ep), el, Line.scan.marked(next), {==},
        +e2 => +em2 => unmarked(t, next, e2, tail(c, t, ep), em2, el))

# the start is in a line, whatever follows
law start.ok:
  for t: String
  {ok(Line.scan.start(), t) == True{} : Bool}

def start.ok(t):
  {==}
