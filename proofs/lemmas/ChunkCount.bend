# a size line with no CR LF is past its limit exactly when it has 65536
# octets or more
import Base
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./ChunkLineRun.bend as Run
import ./ChunkOpenLine.bend as O
import ./ChunkLineWhole.bend as Whole
import ./ChunkTrailer.bend as T
import ./NatOrder.bend as M3

# a held CR is one more octet of the line
def held(cr: Bool, len: Nat) -> Nat:
  match cr:
    case True{}:
      1n+len
    case False{}:
      len

# the octets of the line so far, when the state is one of a line
def tally(s: Line.Scan) -> Maybe<&2, Nat>:
  match s:
    case Line.Size{_phase, _n, _digits, len, cr, _odd}:
      Some{held(cr, len)}
    case _:
      None{}

def said(over: Bool, k: Nat) -> Maybe<&2, Nat>:
  match over:
    case True{}:
      None{}
    case False{}:
      Some{k}

def count.of(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{k}:
      k

def some(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_k}:
      True{}

law none:
  for +k: Nat
  for e: {None{} == Some{k} : Maybe<&2, Nat>}
  {False{} == True{} : Bool}

def none(k, e):
  Equal.cong(Maybe<&2, Nat>, Bool, m => some(m), None{}, Some{k}, e)

law hold:
  for over: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  {tally(Line.scan.within(over, Line.Size{p, n, d, len, True{}, o}))
    == said(over, 1n+len) : Maybe<&2, Nat>}

def hold(over, p, n, d, len, o):
  match over:
    case True{}:
      {==}
    case False{}:
      {==}

law char:
  for over: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  {tally(Line.scan.within(over, Line.scan.char(p, n, d, len, c, o)))
    == said(over, 1n+len) : Maybe<&2, Nat>}

def char(over, p, n, d, len, c, o):
  match over:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Line.Scan, Line.scan.char(p, n, d, len, c, o),
        Run.step(p, n, d, len, c, o), Run.step_is(p, n, d, len, c, o))
        : {tally(_) == Some{1n+len} : Maybe<&2, Nat>}
      {==}

law plain:
  for cr: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  {tally(Line.scan.plain(cr, p, n, d, len, c, o))
    == said(Nat.is_le(65536n, 1n+len), 1n+len) : Maybe<&2, Nat>}

def plain(cr, p, n, d, len, c, o):
  match cr:
    case True{}:
      hold(Nat.is_le(65536n, 1n+len), p, n, d, len, o)
    case False{}:
      char(Nat.is_le(65536n, 1n+len), p, n, d, len, c, o)

law after.held:
  for over: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  for +eo: {over == Nat.is_le(65536n, 1n+len) : Bool}
  {tally(Line.scan.after.cr(Line.scan.within(over,
      Line.scan.char(p, n, d, len, '\r', o)), c))
    == said(Nat.is_le(65536n, 2n+len), 2n+len) : Maybe<&2, Nat>}

def after.held(over, p, n, d, len, c, o, eo):
  match over:
    case True{}:
      %Equal.sym(Bool, Nat.is_le(65536n, 2n+len), True{},
        Run.le_up(65536n, 1n+len, Equal.sym(Bool, True{},
          Nat.is_le(65536n, 1n+len), eo)))
        : {None{} == said(_, 2n+len) : Maybe<&2, Nat>}
      {==}
    case False{}:
      +s = Line.scan.char(p, n, d, len, '\r', o)
      %Equal.sym(Line.Scan, s, Run.step(p, n, d, len, '\r', o),
        Run.step_is(p, n, d, len, '\r', o))
        : {tally(Line.scan.after.cr(_, c))
          == said(Nat.is_le(65536n, 2n+len), 2n+len) : Maybe<&2, Nat>}
      plain(Char.is_eq(c, '\r'), Run.phase.of(s), Run.n.of(s),
        Run.digits.of(s), 1n+len, c, Bool.or(o, Run.odd.of(s)))

law followed:
  for lf: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  for e: {lf == False{} : Bool}
  {tally(Line.scan.followed(lf, p, n, d, len, c, o))
    == said(Nat.is_le(65536n, 2n+len), 2n+len) : Maybe<&2, Nat>}

def followed(lf, p, n, d, len, c, o, e):
  match lf:
    case True{}:
      M1.eq.bit.absurd(&2, {tally(Line.scan.end(p, n, len))
        == said(Nat.is_le(65536n, 2n+len), 2n+len) : Maybe<&2, Nat>},
        Equal.sym(Bool, True{}, False{}, e))
    case False{}:
      after.held(Nat.is_le(65536n, 1n+len), p, n, d, len, c, o, {==})

# one octet of a line is one more
law size:
  for cr: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  for +t: String
  for e: {O.ok.cr(cr, SCon{c, t}) == True{} : Bool}
  {tally(Line.scan.size(cr, p, n, d, len, c, o))
    == said(Nat.is_le(65536n, 1n+held(cr, len)), 1n+held(cr, len))
    : Maybe<&2, Nat>}

def size(cr, p, n, d, len, c, o, t, e):
  match cr:
    case False{}:
      plain(Char.is_eq(c, '\r'), p, n, d, len, c, o)
    case True{}:
      followed(Char.is_eq(c, '\n'), p, n, d, len, c, o,
        O.held.lf(t, Char.is_eq(c, '\n'), e))

law octet:
  for s: Line.Scan
  for +c: Char
  for +t: String
  for +k: Nat
  for +e: {O.ok(s, SCon{c, t}) == True{} : Bool}
  for es: {tally(s) == Some{k} : Maybe<&2, Nat>}
  {tally(Line.scan.octet(s, c)) == said(Nat.is_le(65536n, 1n+k), 1n+k)
    : Maybe<&2, Nat>}

def octet(s, c, t, k, e, es):
  match s:
    case Line.Size{p, n, d, len, cr, o}:
      %Equal.cong(Maybe<&2, Nat>, Nat, m => count.of(m), Some{held(cr, len)},
        Some{k}, es)
        : {tally(Line.scan.size(cr, p, n, d, len, c, o))
          == said(Nat.is_le(65536n, 1n+_), 1n+_) : Maybe<&2, Nat>}
      size(cr, p, n, d, len, c, o, t, e)
    case Line.Long{}:
      M1.eq.bit.absurd(&2, {tally(Line.Long{}) == said(Nat.is_le(65536n, 1n+k),
        1n+k) : Maybe<&2, Nat>}, none(k, es))
    case Line.Octets{_left}:
      M1.eq.bit.absurd(&2, {tally(Line.scan.octet(s, c))
        == said(Nat.is_le(65536n, 1n+k), 1n+k) : Maybe<&2, Nat>}, e)
    case Line.DataCr{}:
      M1.eq.bit.absurd(&2, {tally(Line.scan.octet(s, c))
        == said(Nat.is_le(65536n, 1n+k), 1n+k) : Maybe<&2, Nat>}, e)
    case Line.DataLf{}:
      M1.eq.bit.absurd(&2, {tally(Line.scan.octet(s, c))
        == said(Nat.is_le(65536n, 1n+k), 1n+k) : Maybe<&2, Nat>}, e)
    case Line.Torn{}:
      M1.eq.bit.absurd(&2, {tally(Line.scan.octet(s, c))
        == said(Nat.is_le(65536n, 1n+k), 1n+k) : Maybe<&2, Nat>}, e)
    case Line.Trail{_m, _total, _run}:
      M1.eq.bit.absurd(&2, {tally(Line.scan.octet(s, c))
        == said(Nat.is_le(65536n, 1n+k), 1n+k) : Maybe<&2, Nat>}, e)
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, {tally(Line.scan.octet(s, c))
        == said(Nat.is_le(65536n, 1n+k), 1n+k) : Maybe<&2, Nat>}, e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {tally(Line.scan.octet(s, c))
        == said(Nat.is_le(65536n, 1n+k), 1n+k) : Maybe<&2, Nat>}, e)
    case Line.Short{}:
      M1.eq.bit.absurd(&2, {tally(Line.scan.octet(s, c))
        == said(Nat.is_le(65536n, 1n+k), 1n+k) : Maybe<&2, Nat>}, e)

# in a line's states, no count means past the limit
law long:
  for s: Line.Scan
  for +over: Bool
  for +k: Nat
  for +e: {O.ok(s, "") == True{} : Bool}
  for es: {tally(s) == said(over, k) : Maybe<&2, Nat>}
  {O.long(s) == over : Bool}

def long(s, over, k, e, es):
  match s over:
    case Line.Size{_p, _n, _d, _len, _cr, _o} False{}:
      {==}
    case Line.Size{_p, _n, _d, len, cr, _o} True{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Nat>, Bool,
          m => some(m), Some{held(cr, len)}, None{}, es)))
    case Line.Long{} True{}:
      {==}
    case Line.Long{} False{}:
      Equal.sym(Bool, False{}, True{}, none(k, es))
    case Line.Octets{_left} _:
      M1.eq.bit.absurd(&2, {False{} == over : Bool}, e)
    case Line.DataCr{} _:
      M1.eq.bit.absurd(&2, {False{} == over : Bool}, e)
    case Line.DataLf{} _:
      M1.eq.bit.absurd(&2, {False{} == over : Bool}, e)
    case Line.Torn{} _:
      M1.eq.bit.absurd(&2, {False{} == over : Bool}, e)
    case Line.Trail{_m, _total, _run} _:
      M1.eq.bit.absurd(&2, {False{} == over : Bool}, e)
    case Line.Finished{_clean} _:
      M1.eq.bit.absurd(&2, {False{} == over : Bool}, e)
    case Line.BadSize{} _:
      M1.eq.bit.absurd(&2, {False{} == over : Bool}, e)
    case Line.Short{} _:
      M1.eq.bit.absurd(&2, {False{} == over : Bool}, e)

# a state of a line before some text is one before none
law before:
  for s: Line.Scan
  for +t: String
  for e: {O.ok(s, t) == True{} : Bool}
  {O.ok(s, "") == True{} : Bool}

def before(s, t, e):
  match s:
    case Line.Size{_p, _n, _d, _len, cr, _odd}:
      match cr:
        case True{}:
          {==}
        case False{}:
          {==}
    case Line.Long{}:
      {==}
    case Line.Octets{_left}:
      e
    case Line.DataCr{}:
      e
    case Line.DataLf{}:
      e
    case Line.Torn{}:
      e
    case Line.Trail{_m, _total, _run}:
      e
    case Line.Finished{_clean}:
      e
    case Line.BadSize{}:
      e
    case Line.Short{}:
      e

# LAW: a line with no CR LF is Long exactly past its limit
law line:
  for t: String
  for +s: Line.Scan
  for +k: Nat
  for +e: {O.ok(s, t) == True{} : Bool}
  for +ep: {Run.plain(t) == True{} : Bool}
  for +es: {tally(s) == Some{k} : Maybe<&2, Nat>}
  for +ek: {Nat.is_le(65536n, k) == False{} : Bool}
  {O.long(Line.scan.text(t, s))
    == Nat.is_le(65536n, Nat.add(k, String.length(t))) : Bool}

# past the limit at this octet, so past it with the rest
law past.on:
  for +k: Nat
  for +j: Nat
  for +e: {Nat.is_le(65536n, 1n+k) == True{} : Bool}
  {Nat.is_le(65536n, Nat.add(k, 1n+j)) == True{} : Bool}

def past.on(k, j, e):
  %Equal.sym(Nat, Nat.add(k, 1n+j), Nat.add(1n+k, j), M3.add_succ(k, j))
    : {Nat.is_le(65536n, _) == True{} : Bool}
  T.over_le(65536n, 1n+k, j, e)

law line.on:
  for +c: Char
  for +t: String
  for +s: Line.Scan
  for +k: Nat
  for +ep: {Run.plain(t) == True{} : Bool}
  for r: O.Step(Line.scan.marked(s), Line.scan.octet(s, c), t)
  for over: Bool
  for +eo: {over == Nat.is_le(65536n, 1n+k) : Bool}
  for +et: {tally(Line.scan.octet(s, c)) == said(over, 1n+k)
    : Maybe<&2, Nat>}
  for ih: @+e: {O.ok(Line.scan.octet(s, c), t) == True{} : Bool} ->
    @+es: {tally(Line.scan.octet(s, c)) == Some{1n+k} : Maybe<&2, Nat>} ->
    @+ek: {Nat.is_le(65536n, 1n+k) == False{} : Bool} ->
    {O.long(Line.scan.text(t, Line.scan.octet(s, c)))
      == Nat.is_le(65536n, Nat.add(1n+k, String.length(t))) : Bool}
  {O.long(Line.scan.text(t, Line.scan.octet(s, c)))
    == Nat.is_le(65536n, Nat.add(k, 1n+String.length(t))) : Bool}

def line.on(c, t, s, k, ep, r, over, eo, et, ih):
  (+e2, _m) = r
  match over:
    case True{}:
      +full = {Equal.sym(Bool, True{}, Nat.is_le(65536n, 1n+k), eo)
        : {Nat.is_le(65536n, 1n+k) == True{} : Bool}}
      +next = Line.scan.octet(s, c)
      +ln = {long(next, True{}, 1n+k, before(next, t, e2), et)
        : {O.long(next) == True{} : Bool}}
      Equal.trans(Bool, O.long(Line.scan.text(t, next)), True{},
        Nat.is_le(65536n, Nat.add(k, 1n+String.length(t))),
        Equal.cong(Line.Scan, Bool, x => O.long(x), Line.scan.text(t, next),
          Line.Long{}, Whole.long.is(next, t, ln)),
        Equal.sym(Bool, Nat.is_le(65536n, Nat.add(k, 1n+String.length(t))),
          True{}, past.on(k, String.length(t), full)))
    case False{}:
      %Equal.sym(Nat, Nat.add(k, 1n+String.length(t)),
        Nat.add(1n+k, String.length(t)), M3.add_succ(k, String.length(t)))
        : {O.long(Line.scan.text(t, Line.scan.octet(s, c)))
          == Nat.is_le(65536n, _) : Bool}
      ih(e2, et, Equal.sym(Bool, False{}, Nat.is_le(65536n, 1n+k), eo))

def line(t, s, k, e, ep, es, ek):
  match t:
    case SNil{}:
      %Equal.sym(Nat, Nat.add(k, 0n), k, M3.add_zero(k))
        : {O.long(s) == Nat.is_le(65536n, _) : Bool}
      %Equal.sym(Bool, Nat.is_le(65536n, k), False{}, ek)
        : {O.long(s) == _ : Bool}
      long(s, False{}, k, before(s, "", e), es)
    case SCon{+c, +rest}:
      +next = Line.scan.octet(s, c)
      line.on(c, rest, s, k, O.tail(c, rest, ep), O.octet(s, c, rest, e, ep),
        Nat.is_le(65536n, 1n+k), {==}, octet(s, c, rest, k, e, es),
        +e2 => +es2 => +ek2 => line(rest, next, 1n+k, e2, O.tail(c, rest, ep),
          es2, ek2))
