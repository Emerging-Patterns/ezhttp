# a size line and the CR after it: the CR is held, and the mark is the line's
import Base
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./ChunkLineRun.bend as Run
import ./ChunkTrailer.bend as T
import ./EqualMeansOne.bend as One

# the state of a line `f` with a CR held, unless it is past its limit
def held(+f: Line.Scan) -> Line.Scan:
  Line.scan.within(Nat.is_le(65536n, 1n+Run.len.of(f)),
    Line.Size{Run.phase.of(f), Run.n.of(f), Run.digits.of(f), Run.len.of(f),
      True{}, Run.odd.of(f)})

law at.end:
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  {Line.scan.text("\r", Run.open(p, n, d, len, o))
    == held(Run.open(p, n, d, len, o)) : Line.Scan}

def at.end(p, n, d, len, o):
  {==}

law long:
  for +t: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +e: {Nat.is_le(65536n, 1n+len) == True{} : Bool}
  for over: {Nat.is_le(65536n,
    1n+Run.len.of(Run.chars(t, Run.open(p, n, d, len, o)))) == True{} : Bool}
  {Line.Long{} == held(Run.chars(t, Run.open(p, n, d, len, o))) : Line.Scan}

def long(t, p, n, d, len, o, e, over):
  +f = Run.chars(t, Run.open(p, n, d, len, o))
  %Equal.sym(Bool, Nat.is_le(65536n, 1n+Run.len.of(f)), True{}, over)
    : {Line.Long{} == Line.scan.within(_, Line.Size{Run.phase.of(f),
      Run.n.of(f), Run.digits.of(f), Run.len.of(f), True{}, Run.odd.of(f)})
      : Line.Scan}
  {==}

# a line one longer than `len` is past the limit with all the rest of it
law over:
  for +c: Char
  for +t: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +e: {Nat.is_le(65536n, 1n+len) == True{} : Bool}
  {Line.Long{} == held(Run.chars(SCon{c, t}, Run.open(p, n, d, len, o)))
    : Line.Scan}

def over(c, t, p, n, d, len, o, e):
  +s = Line.scan.char(p, n, d, len, c, o)
  +w = Run.step(p, n, d, len, c, o)
  %Equal.sym(Line.Scan, s, w, Run.step_is(p, n, d, len, c, o))
    : {Line.Long{} == held(Run.chars(t, _)) : Line.Scan}
  long(t, Run.phase.of(s), Run.n.of(s), Run.digits.of(s), 1n+len,
    Bool.or(o, Run.odd.of(s)), Run.le_up(65536n, 1n+len, e),
    Run.le_up(65536n,
      Run.len.of(Run.chars(t, Run.open(Run.phase.of(s), Run.n.of(s),
        Run.digits.of(s), 1n+len, Bool.or(o, Run.odd.of(s))))),
      Run.long_end(65536n, t, Run.phase.of(s), Run.n.of(s), Run.digits.of(s),
        1n+len, Bool.or(o, Run.odd.of(s)), e)))

# a CR held and then an octet that is no LF is the CR taken and the octet
law next:
  for t: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +el: {False{} == Nat.is_le(65536n, 1n+len) : Bool}
  for +e: {Bool.not(String.starts_with(t, "\n")) == True{} : Bool}
  {Line.scan.text(t ++ "\r", Line.Size{p, n, d, len, True{}, o})
    == Line.scan.text(t ++ "\r", Run.step(p, n, d, len, '\r', o)) : Line.Scan}

def next(t, p, n, d, len, o, el, e):
  match t:
    case SNil{}:
      Run.after_held(p, n, d, len, o, '\r', el, {==})
    case SCon{+h, +w}:
      Equal.cong(Line.Scan, Line.Scan, x => Line.scan.text(w ++ "\r", x),
        Line.scan.octet(Line.Size{p, n, d, len, True{}, o}, h),
        Line.scan.octet(Run.step(p, n, d, len, '\r', o), h),
        Run.after_held(p, n, d, len, o, h, el,
          Run.lf_first(w, Char.is_eq(h, '\n'), e)))

law end:
  for b: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +ep: {Run.plain(b) == True{} : Bool}
  {Line.scan.text(b ++ "\r", Run.open(p, n, d, len, o))
    == held(Run.chars(b, Run.open(p, n, d, len, o))) : Line.Scan}

law end.go:
  for +c: Char
  for +t: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for long: Bool
  for +el: {long == Nat.is_le(65536n, 1n+len) : Bool}
  for cr: Bool
  for +ec: {cr == Char.is_eq(c, '\r') : Bool}
  for +ep: {Run.plain(SCon{c, t}) == True{} : Bool}
  for ih: @+p: Line.Phase -> @+n: Nat -> @+d: Nat -> @+len: Nat ->
    @+o: Bool -> {Line.scan.text(t ++ "\r", Run.open(p, n, d, len, o))
      == held(Run.chars(t, Run.open(p, n, d, len, o))) : Line.Scan}
  {Line.scan.text(t ++ "\r", Line.scan.plain(cr, p, n, d, len, c, o))
    == held(Run.chars(SCon{c, t}, Run.open(p, n, d, len, o))) : Line.Scan}

def end.go(c, t, p, n, d, len, o, long, el, cr, ec, ep, ih):
  match long cr:
    case True{} True{}:
      %Equal.sym(Line.Scan,
        held(Run.chars(SCon{c, t}, Run.open(p, n, d, len, o))), Line.Long{},
        Equal.sym(Line.Scan, Line.Long{},
          held(Run.chars(SCon{c, t}, Run.open(p, n, d, len, o))),
          over(c, t, p, n, d, len, o,
            Equal.sym(Bool, True{}, Nat.is_le(65536n, 1n+len), el))))
        : {Line.scan.text(t ++ "\r", Line.scan.held(p, n, d, len, o)) == _
          : Line.Scan}
      %el : {Line.scan.text(t ++ "\r",
        Line.scan.within(_, Line.Size{p, n, d, len, True{}, o}))
        == Line.Long{} : Line.Scan}
      T.stuck.long(t ++ "\r")
    case True{} False{}:
      %Equal.sym(Line.Scan,
        held(Run.chars(SCon{c, t}, Run.open(p, n, d, len, o))), Line.Long{},
        Equal.sym(Line.Scan, Line.Long{},
          held(Run.chars(SCon{c, t}, Run.open(p, n, d, len, o))),
          over(c, t, p, n, d, len, o,
            Equal.sym(Bool, True{}, Nat.is_le(65536n, 1n+len), el))))
        : {Line.scan.text(t ++ "\r", Line.scan.more(p, n, d, len, c, o)) == _
          : Line.Scan}
      %el : {Line.scan.text(t ++ "\r",
        Line.scan.within(_, Line.scan.char(p, n, d, len, c, o)))
        == Line.Long{} : Line.Scan}
      T.stuck.long(t ++ "\r")
    case False{} False{}:
      %el : {Line.scan.text(t ++ "\r",
        Line.scan.within(_, Line.scan.char(p, n, d, len, c, o)))
        == held(Run.chars(t, Line.scan.char(p, n, d, len, c, o))) : Line.Scan}
      %Equal.sym(Line.Scan, Line.scan.char(p, n, d, len, c, o),
        Run.step(p, n, d, len, c, o), Run.step_is(p, n, d, len, c, o))
        : {Line.scan.text(t ++ "\r", _) == held(Run.chars(t, _)) : Line.Scan}
      +s = Line.scan.char(p, n, d, len, c, o)
      ih(Run.phase.of(s), Run.n.of(s), Run.digits.of(s), 1n+len,
        Bool.or(o, Run.odd.of(s)))
    case False{} True{}:
      +er = One.char_eq_true(c, '\r', Equal.sym(Bool, True{},
        Char.is_eq(c, '\r'), ec))
      +s = Line.scan.char(p, n, d, len, '\r', o)
      %el : {Line.scan.text(t ++ "\r",
        Line.scan.within(_, Line.Size{p, n, d, len, True{}, o}))
        == held(Run.chars(t, Line.scan.char(p, n, d, len, c, o))) : Line.Scan}
      %Equal.sym(Char, c, '\r', er)
        : {Line.scan.text(t ++ "\r", Line.Size{p, n, d, len, True{}, o})
          == held(Run.chars(t, Line.scan.char(p, n, d, len, _, o)))
          : Line.Scan}
      %Equal.sym(Line.Scan, s, Run.step(p, n, d, len, '\r', o),
        Run.step_is(p, n, d, len, '\r', o))
        : {Line.scan.text(t ++ "\r", Line.Size{p, n, d, len, True{}, o})
          == held(Run.chars(t, _)) : Line.Scan}
      Equal.trans(Line.Scan,
        Line.scan.text(t ++ "\r", Line.Size{p, n, d, len, True{}, o}),
        Line.scan.text(t ++ "\r", Run.step(p, n, d, len, '\r', o)),
        held(Run.chars(t, Run.step(p, n, d, len, '\r', o))),
        next(t, p, n, d, len, o, el, M1.eq.and.left(
          Bool.not(String.starts_with(t, "\n")), Run.plain(t),
          Equal.trans(Bool,
            Bool.and(Bool.not(String.starts_with(t, "\n")), Run.plain(t)),
            Run.plain(SCon{c, t}), True{},
            Equal.cong(Bool, Bool, x => Bool.and(Bool.not(Bool.and(x,
              String.starts_with(t, "\n"))), Run.plain(t)), True{},
              Char.is_eq(c, '\r'), ec), ep))),
        ih(Run.phase.of(s), Run.n.of(s), Run.digits.of(s), 1n+len,
          Bool.or(o, Run.odd.of(s))))

def end(b, p, n, d, len, o, ep):
  match b:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      end.go(c, t, p, n, d, len, o, Nat.is_le(65536n, 1n+len), {==},
        Char.is_eq(c, '\r'), {==}, ep,
        +p2 => +n2 => +d2 => +l2 => +o2 => end(t, p2, n2, d2, l2, o2,
          M1.eq.and.right(Bool.not(Bool.and(Char.is_eq(c, '\r'),
            String.starts_with(t, "\n"))), Run.plain(t), ep)))
