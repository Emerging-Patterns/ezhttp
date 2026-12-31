# a whole size line with its CR LF, from the start: the state it leaves, no
# data, every octet walked, and whether any state on the way was marked
import Base
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./ChunkAppend.bend as A
import ./ChunkTrailer.bend as T
import ./ChunkLineRun.bend as Run
import ./ChunkLineVerdict.bend as V
import ./ChunkOpenLine.bend as O
import ./ChunkHeldCr.bend as H

def start() -> Line.Scan:
  Line.scan.start()

# the line's text with its CR LF after it, more after that or not
def lf(b: String, a: String) -> String:
  b ++ SCon{'\r', SCon{'\n', a}}

# the state the line leaves
def left(b: String) -> Line.Scan:
  Run.end(Run.chars(b, start()))

law append.assoc:
  for b: String
  for +x: String
  for +y: String
  {(b ++ x) ++ y == b ++ (x ++ y) : String}

def append.assoc(b, x, y):
  match b:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Equal.cong(String, String, s => SCon{h, s}, (t ++ x) ++ y,
        t ++ (x ++ y), append.assoc(t, x, y))

law text:
  for +b: String
  for +a: String
  for +ep: {Run.plain(b) == True{} : Bool}
  {Line.scan.text(lf(b, a), start()) == Line.scan.text(a, left(b))
    : Line.Scan}

def text(b, a, ep):
  Run.run(b, a, Line.Lead{}, 0n, 0n, 0n, False{}, ep)

# a state of a line is one before a CR
law before.cr:
  for s: Line.Scan
  for e: {O.ok(s, "") == True{} : Bool}
  {O.ok(s, "\r") == True{} : Bool}

def before.cr(s, e):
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

# neither the CR nor the LF after a line is data
law data.end:
  for +x: Line.Scan
  for +y: Line.Scan
  for +a: String
  for +e: {O.ok(x, "\r") == True{} : Bool}
  for +ey: {y == Line.scan.octet(x, '\r') : Line.Scan}
  for r: O.Step(Line.scan.marked(x), y, "")
  {Line.scan.data(SCon{'\r', SCon{'\n', a}}, x)
    == Line.scan.data(a, Line.scan.octet(y, '\n')) : String}

def data.end(x, y, a, e, ey, r):
  (+e2, _s) = r
  %ey : {Line.scan.keeps(x, '\r', Line.scan.keeps(_, '\n',
      Line.scan.data(a, Line.scan.octet(_, '\n'))))
    == Line.scan.data(a, Line.scan.octet(y, '\n')) : String}
  %Equal.sym(String,
    Line.scan.keeps(y, '\n', Line.scan.data(a, Line.scan.octet(y, '\n'))),
    Line.scan.data(a, Line.scan.octet(y, '\n')),
    O.data.on(y, '\n', Line.scan.data(a, Line.scan.octet(y, '\n')), "",
      e2))
    : {Line.scan.keeps(x, '\r', _)
      == Line.scan.data(a, Line.scan.octet(y, '\n')) : String}
  O.data.on(x, '\r', Line.scan.data(a, Line.scan.octet(y, '\n')), "\r", e)

# the state before the line's CR
law before:
  for +b: String
  for +ep: {Run.plain(b) == True{} : Bool}
  {O.ok(Line.scan.text(b, start()), "\r") == True{} : Bool}

def before(b, ep):
  before.cr(Line.scan.text(b, start()),
    O.line(b, start(), {==}, ep))

# the state after the CR and LF, by way of the one the line ends in
law by.cr:
  for +b: String
  for +a: String
  for +ep: {Run.plain(b) == True{} : Bool}
  {Line.scan.text(a, Line.scan.octet(Line.scan.octet(
      Line.scan.text(b, start()), '\r'), '\n'))
    == Line.scan.text(a, left(b)) : Line.Scan}

def by.cr(b, a, ep):
  Equal.trans(Line.Scan,
    Line.scan.text(SCon{'\r', SCon{'\n', a}}, Line.scan.text(b, start())),
    Line.scan.text(lf(b, a), start()), Line.scan.text(a, left(b)),
    Equal.sym(Line.Scan, Line.scan.text(lf(b, a), start()),
      Line.scan.text(SCon{'\r', SCon{'\n', a}}, Line.scan.text(b, start())),
      A.text(b, SCon{'\r', SCon{'\n', a}}, start())),
    text(b, a, ep))

law data:
  for +b: String
  for +a: String
  for +ep: {Run.plain(b) == True{} : Bool}
  {Line.scan.data(lf(b, a), start()) == Line.scan.data(a,
    Line.scan.octet(Line.scan.octet(Line.scan.text(b, start()), '\r'), '\n'))
    : String}

def data(b, a, ep):
  +x = Line.scan.text(b, start())
  +y = Line.scan.octet(x, '\r')
  %Equal.sym(String, Line.scan.data(lf(b, a), start()),
    Line.scan.data(b, start())
      ++ Line.scan.data(SCon{'\r', SCon{'\n', a}}, x),
    A.data(b, SCon{'\r', SCon{'\n', a}}, start()))
    : {_ == Line.scan.data(a, Line.scan.octet(y, '\n')) : String}
  %Equal.sym(String, Line.scan.data(b, start()), "",
    O.data(b, start(), {==}, ep))
    : {_ ++ Line.scan.data(SCon{'\r', SCon{'\n', a}}, x)
      == Line.scan.data(a, Line.scan.octet(y, '\n')) : String}
  data.end(x, y, a, before(b, ep), {==},
    O.octet(x, '\r', "", before(b, ep), {==}))

# --- the octets walked ---

# a state that is Long leaves Long
law long.is:
  for s: Line.Scan
  for +t: String
  for e: {O.long(s) == True{} : Bool}
  {Line.scan.text(t, s) == Line.Long{} : Line.Scan}

def long.is(s, t, e):
  match s:
    case Line.Long{}:
      T.stuck.long(t)
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, s) == Line.Long{} : Line.Scan}, e)
    case Line.Octets{_left}:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, s) == Line.Long{} : Line.Scan}, e)
    case Line.DataCr{}:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, s) == Line.Long{} : Line.Scan}, e)
    case Line.DataLf{}:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, s) == Line.Long{} : Line.Scan}, e)
    case Line.Torn{}:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, s) == Line.Long{} : Line.Scan}, e)
    case Line.Trail{_m, _total, _run}:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, s) == Line.Long{} : Line.Scan}, e)
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, s) == Line.Long{} : Line.Scan}, e)
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, s) == Line.Long{} : Line.Scan}, e)
    case Line.Short{}:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, s) == Line.Long{} : Line.Scan}, e)

# a state on the way to one that is not Long is not Long
law short:
  for +s: Line.Scan
  for +t: String
  for +f: Line.Scan
  for +e: {Line.scan.text(t, s) == f : Line.Scan}
  for +el: {O.long(f) == False{} : Bool}
  for now: Bool
  for +en: {now == O.long(s) : Bool}
  {O.long(s) == False{} : Bool}

def short(s, t, f, e, el, now, en):
  match now:
    case False{}:
      Equal.sym(Bool, False{}, O.long(s), en)
    case True{}:
      M1.eq.bit.absurd(&2, {O.long(s) == False{} : Bool},
        Equal.trans(Bool, False{}, O.long(f), True{},
          Equal.sym(Bool, O.long(f), False{}, el),
          Equal.cong(Line.Scan, Bool, x => O.long(x), f, Line.Long{},
            Equal.trans(Line.Scan, f, Line.scan.text(t, s), Line.Long{},
              Equal.sym(Line.Scan, Line.scan.text(t, s), f, e),
              long.is(s, t, Equal.sym(Bool, True{}, O.long(s), en))))))

law walked.end:
  for +x: Line.Scan
  for +a: String
  for +y: Line.Scan
  for +ey: {y == Line.scan.octet(x, '\r') : Line.Scan}
  for +sx: {Line.scan.stops(x) == False{} : Bool}
  for +sy: {Line.scan.stops(y) == False{} : Bool}
  {Line.scan.walked(SCon{'\r', SCon{'\n', a}}, x)
    == 2n+Line.scan.walked(a, Line.scan.octet(y, '\n')) : Nat}

def walked.end(x, a, y, ey, sx, sy):
  %Equal.sym(Bool, Line.scan.stops(x), False{}, sx)
    : {Line.scan.walk.on(_, _u => 1n+Line.scan.walked(SCon{'\n', a},
        Line.scan.octet(x, '\r')))
      == 2n+Line.scan.walked(a, Line.scan.octet(y, '\n')) : Nat}
  %ey : {1n+Line.scan.walk.on(Line.scan.stops(_),
        _u => 1n+Line.scan.walked(a, Line.scan.octet(_, '\n')))
      == 2n+Line.scan.walked(a, Line.scan.octet(y, '\n')) : Nat}
  %Equal.sym(Bool, Line.scan.stops(y), False{}, sy)
    : {1n+Line.scan.walk.on(_,
        _u => 1n+Line.scan.walked(a, Line.scan.octet(y, '\n')))
      == 2n+Line.scan.walked(a, Line.scan.octet(y, '\n')) : Nat}
  {==}

law walked:
  for +b: String
  for +a: String
  for +ep: {Run.plain(b) == True{} : Bool}
  for +el: {O.long(left(b)) == False{} : Bool}
  {Line.scan.walked(lf(b, a), start()) == Nat.add(String.length(b),
    2n+Line.scan.walked(a, Line.scan.octet(Line.scan.octet(
      Line.scan.text(b, start()), '\r'), '\n'))) : Nat}

law walked.go:
  for +b: String
  for +a: String
  for +x: Line.Scan
  for +y: Line.Scan
  for +ex: {x == Line.scan.text(b, start()) : Line.Scan}
  for +ey: {y == Line.scan.octet(x, '\r') : Line.Scan}
  for +ep: {Run.plain(b) == True{} : Bool}
  for +lx: {O.long(x) == False{} : Bool}
  for +ly: {O.long(y) == False{} : Bool}
  for +okx: {O.ok(x, "\r") == True{} : Bool}
  for r: O.Step(Line.scan.marked(x), y, "")
  {Line.scan.walked(lf(b, a), start()) == Nat.add(String.length(b),
    2n+Line.scan.walked(a, Line.scan.octet(y, '\n'))) : Nat}

def walked.go(b, a, x, y, ex, ey, ep, lx, ly, okx, r):
  (+oky, _s) = r
  Equal.trans(Nat, Line.scan.walked(lf(b, a), start()),
    Nat.add(String.length(b),
      Line.scan.walked(SCon{'\r', SCon{'\n', a}}, x)),
    Nat.add(String.length(b),
      2n+Line.scan.walked(a, Line.scan.octet(y, '\n'))),
    Equal.trans(Nat, Line.scan.walked(lf(b, a), start()),
      Nat.add(String.length(b), Line.scan.walked(SCon{'\r', SCon{'\n', a}},
        Line.scan.text(b, start()))),
      Nat.add(String.length(b),
        Line.scan.walked(SCon{'\r', SCon{'\n', a}}, x)),
      O.walked(b, SCon{'\r', SCon{'\n', a}}, start(), {==}, ep,
        Equal.trans(Bool, O.long(Line.scan.text(b, start())), O.long(x),
          False{}, Equal.cong(Line.Scan, Bool, s => O.long(s),
            Line.scan.text(b, start()), x,
            Equal.sym(Line.Scan, x, Line.scan.text(b, start()), ex)), lx)),
      Equal.cong(Line.Scan, Nat,
        s => Nat.add(String.length(b),
          Line.scan.walked(SCon{'\r', SCon{'\n', a}}, s)),
        Line.scan.text(b, start()), x,
        Equal.sym(Line.Scan, x, Line.scan.text(b, start()), ex))),
    Equal.cong(Nat, Nat, n => Nat.add(String.length(b), n),
      Line.scan.walked(SCon{'\r', SCon{'\n', a}}, x),
      2n+Line.scan.walked(a, Line.scan.octet(y, '\n')),
      walked.end(x, a, y, ey, O.going(x, "\r", okx, lx),
        O.going(y, "", oky, ly))))

def walked(b, a, ep, el):
  +x = Line.scan.text(b, start())
  +y = Line.scan.octet(x, '\r')
  +f = left(b)
  +e = {by.cr(b, "", ep) : {Line.scan.octet(y, '\n') == f : Line.Scan}}
  +ly = short(y, "\n", f, e, el, O.long(y), {==})
  +lx = short(x, "\r\n", f, e, el, O.long(x), {==})
  walked.go(b, a, x, y, {==}, {==}, ep, lx, ly, before(b, ep),
    O.octet(x, '\r', "", before(b, ep), {==}))

# --- the mark ---

# a line's end is no state of a line, so it has no mark
law end.going:
  for long: Bool
  for +next: Nat
  for +total: Nat
  for +run: Nat
  {Line.scan.marked(Line.scan.going(long, next, total, run)) == False{} : Bool}

def end.going(long, next, total, run):
  match long:
    case True{}:
      {==}
    case False{}:
      {==}

law end.sized:
  for zero: Bool
  for +n: Nat
  for +len: Nat
  {Line.scan.marked(Line.scan.sized(zero, n, len)) == False{} : Bool}

def end.sized(zero, n, len):
  match zero:
    case True{}:
      end.going(Nat.is_le(65536n, 2n+len), 2n, 2n+len, 0n)
    case False{}:
      {==}

law end.ended:
  for bad: Bool
  for +n: Nat
  for +len: Nat
  {Line.scan.marked(Line.scan.ended(bad, n, len)) == False{} : Bool}

def end.ended(bad, n, len):
  match bad:
    case True{}:
      {==}
    case False{}:
      end.sized(Nat.is_eq(n, 0n), n, len)

law end.within:
  for long: Bool
  for +s: Line.Scan
  for +e: {Line.scan.marked(s) == False{} : Bool}
  {Line.scan.marked(Line.scan.within(long, s)) == False{} : Bool}

def end.within(long, s, e):
  match long:
    case True{}:
      {==}
    case False{}:
      e

law end.unmarked:
  for +s: Line.Scan
  {Line.scan.marked(Run.end(s)) == False{} : Bool}

def end.unmarked(s):
  end.within(Nat.is_lt(65534n, Run.len.of(s)),
    Line.scan.ended(Line.scan.sizeless(Run.phase.of(s)), Run.n.of(s),
      Run.len.of(s)),
    end.ended(Line.scan.sizeless(Run.phase.of(s)), Run.n.of(s),
      Run.len.of(s)))

# a text with no CR LF, and one CR after it
law plain.cr:
  for b: String
  for +ep: {Run.plain(b) == True{} : Bool}
  {Run.plain(b ++ "\r") == True{} : Bool}

law nil.if:
  for +w: String
  for b: Bool
  {String.starts_with.go.if("", w, b) == b : Bool}

def nil.if(w, b):
  match b:
    case True{}:
      M1.eq.starts_nil(w)
    case False{}:
      {==}

law and.false:
  for b: Bool
  {Bool.and(b, False{}) == False{} : Bool}

def and.false(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law plain.head:
  for +c: Char
  for t: String
  for +e: {Bool.not(Bool.and(Char.is_eq(c, '\r'),
    String.starts_with(t, "\n"))) == True{} : Bool}
  {Bool.not(Bool.and(Char.is_eq(c, '\r'),
    String.starts_with(t ++ "\r", "\n"))) == True{} : Bool}

def plain.head(c, t, e):
  match t:
    case SNil{}:
      Equal.cong(Bool, Bool, x => Bool.not(x),
        Bool.and(Char.is_eq(c, '\r'), False{}), False{},
        and.false(Char.is_eq(c, '\r')))
    case SCon{+h, +w}:
      Equal.trans(Bool,
        Bool.not(Bool.and(Char.is_eq(c, '\r'), String.starts_with.go.if("",
          w ++ "\r", Char.is_eq(h, '\n')))),
        Bool.not(Bool.and(Char.is_eq(c, '\r'), String.starts_with.go.if("",
          w, Char.is_eq(h, '\n')))), True{},
        Equal.cong(Bool, Bool,
          x => Bool.not(Bool.and(Char.is_eq(c, '\r'), x)),
          String.starts_with.go.if("", w ++ "\r", Char.is_eq(h, '\n')),
          String.starts_with.go.if("", w, Char.is_eq(h, '\n')),
          Equal.trans(Bool,
            String.starts_with.go.if("", w ++ "\r", Char.is_eq(h, '\n')),
            Char.is_eq(h, '\n'),
            String.starts_with.go.if("", w, Char.is_eq(h, '\n')),
            nil.if(w ++ "\r", Char.is_eq(h, '\n')),
            Equal.sym(Bool,
              String.starts_with.go.if("", w, Char.is_eq(h, '\n')),
              Char.is_eq(h, '\n'), nil.if(w, Char.is_eq(h, '\n'))))), e)

law plain.step:
  for +c: Char
  for +t: String
  for +e: {Run.plain(SCon{c, t}) == True{} : Bool}
  for ih: {Run.plain(t ++ "\r") == True{} : Bool}
  {Run.plain(SCon{c, t ++ "\r"}) == True{} : Bool}

def plain.step(c, t, e, ih):
  +h = Bool.not(Bool.and(Char.is_eq(c, '\r'),
    String.starts_with(t ++ "\r", "\n")))
  %Equal.sym(Bool, h, True{}, plain.head(c, t,
    M1.eq.and.left(Bool.not(Bool.and(Char.is_eq(c, '\r'),
      String.starts_with(t, "\n"))), Run.plain(t), e)))
    : {Bool.and(_, Run.plain(t ++ "\r")) == True{} : Bool}
  ih

def plain.cr(b, ep):
  match b:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      plain.step(c, t, ep, plain.cr(t, O.tail(c, t, ep)))

# the mark of the held state is the line's
law held.marked:
  for long: Bool
  for +f: Line.Scan
  for +el: {O.long(Line.scan.within(long, Line.Size{Run.phase.of(f),
    Run.n.of(f), Run.digits.of(f), Run.len.of(f), True{}, Run.odd.of(f)}))
    == False{} : Bool}
  {Line.scan.marked(Line.scan.within(long, Line.Size{Run.phase.of(f),
    Run.n.of(f), Run.digits.of(f), Run.len.of(f), True{}, Run.odd.of(f)}))
    == Run.odd.of(f) : Bool}

def held.marked(long, f, el):
  match long:
    case True{}:
      M1.eq.bit.absurd(&2, {False{} == Run.odd.of(f) : Bool},
        Equal.sym(Bool, True{}, False{}, el))
    case False{}:
      {==}

# no state up to and with the line's CR was marked exactly when the line's is
# not
law unmarked.cr:
  for +b: String
  for +y: Line.Scan
  for +ey: {y == Line.scan.text(b ++ "\r", start()) : Line.Scan}
  for +ep: {Run.plain(b) == True{} : Bool}
  for +ly: {O.long(y) == False{} : Bool}
  {Line.scan.unmarked(b ++ "\r", start())
    == Bool.not(Run.odd.of(Run.chars(b, start()))) : Bool}

def unmarked.cr(b, y, ey, ep, ly):
  +f = Run.chars(b, start())
  +t = Line.scan.text(b ++ "\r", start())
  +eh = {H.end(b, Line.Lead{}, 0n, 0n, 0n, False{}, ep)
    : {t == H.held(f) : Line.Scan}}
  +lt = {Equal.trans(Bool, O.long(t), O.long(y), False{},
    Equal.cong(Line.Scan, Bool, s => O.long(s), t, y,
      Equal.sym(Line.Scan, y, t, ey)), ly) : {O.long(t) == False{} : Bool}}
  +lh = {Equal.trans(Bool, O.long(H.held(f)), O.long(t), False{},
    Equal.cong(Line.Scan, Bool, s => O.long(s), H.held(f), t,
      Equal.sym(Line.Scan, t, H.held(f), eh)), lt)
    : {O.long(H.held(f)) == False{} : Bool}}
  Equal.trans(Bool, Line.scan.unmarked(b ++ "\r", start()),
    Bool.not(Line.scan.marked(t)), Bool.not(Run.odd.of(f)),
    O.unmarked(b ++ "\r", start(), {==}, plain.cr(b, ep), {==}, lt),
    Equal.cong(Bool, Bool, x => Bool.not(x), Line.scan.marked(t),
      Run.odd.of(f),
      Equal.trans(Bool, Line.scan.marked(t), Line.scan.marked(H.held(f)),
        Run.odd.of(f),
        Equal.cong(Line.Scan, Bool, s => Line.scan.marked(s), t, H.held(f),
          eh),
        held.marked(Nat.is_le(65536n, 1n+Run.len.of(f)), f, lh))))

law unmarked.lf:
  for +y: Line.Scan
  for +a: String
  for +z: Line.Scan
  for +ez: {Line.scan.octet(y, '\n') == z : Line.Scan}
  for +em: {Line.scan.marked(z) == False{} : Bool}
  {Line.scan.unmarked(SCon{'\n', a}, y) == Line.scan.unmarked(a, z) : Bool}

def unmarked.lf(y, a, z, ez, em):
  %Equal.sym(Line.Scan, Line.scan.octet(y, '\n'), z, ez)
    : {Bool.and(Bool.not(Line.scan.marked(_)), Line.scan.unmarked(a, _))
      == Line.scan.unmarked(a, z) : Bool}
  %Equal.sym(Bool, Line.scan.marked(z), False{}, em)
    : {Bool.and(Bool.not(_), Line.scan.unmarked(a, z))
      == Line.scan.unmarked(a, z) : Bool}
  {==}

law unmarked:
  for +b: String
  for +a: String
  for +ep: {Run.plain(b) == True{} : Bool}
  for +el: {O.long(left(b)) == False{} : Bool}
  {Line.scan.unmarked(lf(b, a), start()) == Bool.and(
    Bool.not(Run.odd.of(Run.chars(b, start()))),
    Line.scan.unmarked(a, left(b))) : Bool}

law unmarked.go:
  for +b: String
  for +a: String
  for +y: Line.Scan
  for +ey: {y == Line.scan.text(b ++ "\r", start()) : Line.Scan}
  for +ep: {Run.plain(b) == True{} : Bool}
  for +ly: {O.long(y) == False{} : Bool}
  for +ez: {Line.scan.octet(y, '\n') == left(b) : Line.Scan}
  {Line.scan.unmarked(lf(b, a), start()) == Bool.and(
    Bool.not(Run.odd.of(Run.chars(b, start()))),
    Line.scan.unmarked(a, left(b))) : Bool}

def unmarked.go(b, a, y, ey, ep, ly, ez):
  %append.assoc(b, "\r", SCon{'\n', a})
    : {Line.scan.unmarked(_, start()) == Bool.and(
      Bool.not(Run.odd.of(Run.chars(b, start()))),
      Line.scan.unmarked(a, left(b))) : Bool}
  %Equal.sym(Bool, Line.scan.unmarked((b ++ "\r") ++ SCon{'\n', a}, start()),
    Bool.and(Line.scan.unmarked(b ++ "\r", start()),
      Line.scan.unmarked(SCon{'\n', a},
        Line.scan.text(b ++ "\r", start()))),
    A.unmarked(b ++ "\r", SCon{'\n', a}, start()))
    : {_ == Bool.and(Bool.not(Run.odd.of(Run.chars(b, start()))),
      Line.scan.unmarked(a, left(b))) : Bool}
  %ey : {Bool.and(Line.scan.unmarked(b ++ "\r", start()),
      Line.scan.unmarked(SCon{'\n', a}, _))
    == Bool.and(Bool.not(Run.odd.of(Run.chars(b, start()))),
      Line.scan.unmarked(a, left(b))) : Bool}
  %Equal.sym(Bool, Line.scan.unmarked(b ++ "\r", start()),
    Bool.not(Run.odd.of(Run.chars(b, start()))),
    unmarked.cr(b, y, ey, ep, ly))
    : {Bool.and(_, Line.scan.unmarked(SCon{'\n', a}, y))
      == Bool.and(Bool.not(Run.odd.of(Run.chars(b, start()))),
        Line.scan.unmarked(a, left(b))) : Bool}
  Equal.cong(Bool, Bool,
    x => Bool.and(Bool.not(Run.odd.of(Run.chars(b, start()))), x),
    Line.scan.unmarked(SCon{'\n', a}, y), Line.scan.unmarked(a, left(b)),
    unmarked.lf(y, a, left(b), ez, end.unmarked(Run.chars(b, start()))))

def unmarked(b, a, ep, el):
  +y = Line.scan.text(b ++ "\r", start())
  +f = left(b)
  +w = Line.scan.octet(y, '\n')
  +ez = {Equal.trans(Line.Scan, w,
    Line.scan.text((b ++ "\r") ++ "\n", start()), f,
    Equal.sym(Line.Scan, Line.scan.text((b ++ "\r") ++ "\n", start()), w,
      A.text(b ++ "\r", "\n", start())),
    Equal.trans(Line.Scan, Line.scan.text((b ++ "\r") ++ "\n", start()),
      Line.scan.text(lf(b, ""), start()), f,
      Equal.cong(String, Line.Scan, s => Line.scan.text(s, start()),
        (b ++ "\r") ++ "\n", lf(b, ""), append.assoc(b, "\r", "\n")),
      text(b, "", ep))) : {w == f : Line.Scan}}
  +ly = short(y, "\n", f, ez, el, O.long(y), {==})
  unmarked.go(b, a, y, {==}, ep, ly, ez)
