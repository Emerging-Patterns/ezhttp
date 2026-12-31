# the machine over a size line and its CR LF: it ends as `scan.end` of the
# line's characters taken one at a time, a CR without its LF one of them
import Base
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./EqualMeansOne.bend as One

# --- the parts of a size-line state ---

def phase.of(s: Line.Scan) -> Line.Phase:
  match s:
    case Line.Size{phase, _n, _digits, _len, _cr, _odd}:
      phase
    case _:
      Line.NoSize{}

def n.of(s: Line.Scan) -> Nat:
  match s:
    case Line.Size{_phase, n, _digits, _len, _cr, _odd}:
      n
    case _:
      0n

def digits.of(s: Line.Scan) -> Nat:
  match s:
    case Line.Size{_phase, _n, digits, _len, _cr, _odd}:
      digits
    case _:
      0n

def len.of(s: Line.Scan) -> Nat:
  match s:
    case Line.Size{_phase, _n, _digits, len, _cr, _odd}:
      len
    case _:
      0n

def odd.of(s: Line.Scan) -> Bool:
  match s:
    case Line.Size{_phase, _n, _digits, _len, _cr, odd}:
      odd
    case _:
      False{}

# a state as a line's, of `len` octets, odd when `odd` or it was
def shape(+s: Line.Scan, len: Nat, odd: Bool) -> Line.Scan:
  Line.Size{phase.of(s), n.of(s), digits.of(s), len, False{},
    Bool.or(odd, odd.of(s))}

# --- an octet of a line leaves a line one longer, no less odd ---

law leaf:
  for p: Line.Phase
  for n: Nat
  for d: Nat
  for len: Nat
  for o: Bool
  for +x: Bool
  for e: {Bool.or(o, x) == x : Bool}
  {Line.Size{p, n, d, len, False{}, x}
    == Line.Size{p, n, d, len, False{}, Bool.or(o, x)} : Line.Scan}

def leaf(p, n, d, len, o, x, e):
  Equal.cong(Bool, Line.Scan, b => Line.Size{p, n, d, len, False{}, b}, x,
    Bool.or(o, x), Equal.sym(Bool, Bool.or(o, x), x, e))

law or_true:
  for b: Bool
  {Bool.or(b, True{}) == True{} : Bool}

def or_true(b):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

law or_self:
  for b: Bool
  {Bool.or(b, b) == b : Bool}

def or_self(b):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

law shape_digit:
  for fits: Bool
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +v: U32
  for +o: Bool
  {Line.scan.digit(fits, n, d, len, v, o)
    == shape(Line.scan.digit(fits, n, d, len, v, o), len, o) : Line.Scan}

def shape_digit(fits, n, d, len, v, o):
  match fits:
    case True{}:
      leaf(Line.Digits{}, Nat.add(Nat.mul(n, 16n), U32.to_nat(v)), 1n+d, len,
        o, o, or_self(o))
    case False{}:
      leaf(Line.NoSize{}, n, d, len, o, True{}, or_true(o))

law shape_zero:
  for zero: Bool
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +v: U32
  for +o: Bool
  {Line.scan.zero(zero, n, d, len, v, o)
    == shape(Line.scan.zero(zero, n, d, len, v, o), len, o) : Line.Scan}

def shape_zero(zero, n, d, len, v, o):
  match zero:
    case True{}:
      leaf(Line.Zeros{}, n, d, len, o, o, or_self(o))
    case False{}:
      shape_digit(True{}, n, d, len, v, o)

law shape_in:
  for hex: Bool
  for p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +v: U32
  for zero: Bool
  for +o: Bool
  {Line.scan.in(hex, p, n, d, len, v, zero, o)
    == shape(Line.scan.in(hex, p, n, d, len, v, zero, o), len, o) : Line.Scan}

def shape_in(hex, p, n, d, len, v, zero, o):
  match hex:
    case False{}:
      leaf(Line.NoSize{}, n, d, len, o, True{}, or_true(o))
    case True{}:
      match p:
        case Line.Lead{}:
          shape_zero(zero, n, d, len, v, o)
        case Line.Zeros{}:
          shape_zero(zero, n, d, len, v, o)
        case Line.Digits{}:
          shape_digit(Nat.is_lt(d, 11n), n, d, len, v, o)
        case Line.After{}:
          leaf(Line.NoSize{}, n, d, len, o, True{}, or_true(o))
        case Line.Extension{}:
          leaf(Line.Extension{}, n, d, len, o, True{}, or_true(o))
        case Line.NoSize{}:
          leaf(Line.NoSize{}, n, d, len, o, True{}, or_true(o))

law shape_other:
  for semi: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for c: Char
  for +o: Bool
  {Line.scan.other(semi, p, n, d, len, c, o)
    == shape(Line.scan.other(semi, p, n, d, len, c, o), len, o) : Line.Scan}

def shape_other(semi, p, n, d, len, c, o):
  match semi:
    case True{}:
      leaf(Line.scan.after.semi(p), n, d, len, o, True{}, or_true(o))
    case False{}:
      +x = c
      +v = Line.scan.hex.of(Char.to_u32(x))
      shape_in(U32.is_lt(v, 16), p, n, d, len, v, Char.is_eq(x, '0'), o)

law shape_spaced:
  for blank: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  {Line.scan.spaced(blank, p, n, d, len, c, o)
    == shape(Line.scan.spaced(blank, p, n, d, len, c, o), len, o) : Line.Scan}

def shape_spaced(blank, p, n, d, len, c, o):
  match blank:
    case True{}:
      leaf(Line.scan.after.blank(p), n, d, len, o, True{}, or_true(o))
    case False{}:
      shape_other(Char.is_eq(c, ';'), p, n, d, len, c, o)

law shape_open:
  for over: Bool
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  {Line.scan.open(over, p, n, d, len, c, o)
    == shape(Line.scan.open(over, p, n, d, len, c, o), len, o) : Line.Scan}

def shape_open(over, p, n, d, len, c, o):
  match over:
    case True{}:
      leaf(p, n, d, len, o, True{}, or_true(o))
    case False{}:
      shape_spaced(Line.scan.blank(c), p, n, d, len, c, o)

law shape_char:
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  {Line.scan.char(p, n, d, len, c, o)
    == shape(Line.scan.char(p, n, d, len, c, o), 1n+len, o) : Line.Scan}

def shape_char(p, n, d, len, c, o):
  shape_open(Line.scan.over(p), p, n, d, 1n+len, c, o)

# --- the characters of a line, one at a time ---

# a character of a line, however long the line gets
def char(s: Line.Scan, +c: Char) -> Line.Scan:
  match s:
    case Line.Size{phase, n, digits, len, _cr, odd}:
      Line.scan.char(phase, n, digits, len, c, odd)
    case other:
      other

def chars(t: String, s: Line.Scan) -> Line.Scan:
  match t:
    case SNil{}:
      s
    case SCon{c, rest}:
      chars(rest, char(s, c))

# what a line that ends in this state is
def end(+s: Line.Scan) -> Line.Scan:
  Line.scan.end(phase.of(s), n.of(s), len.of(s))

# a line's state, no CR held
def open(p: Line.Phase, n: Nat, d: Nat, len: Nat, o: Bool) -> Line.Scan:
  Line.Size{p, n, d, len, False{}, o}

# a character taken, in the parts the next one reads
def step(
  +p: Line.Phase,
  +n: Nat,
  +d: Nat,
  +len: Nat,
  +c: Char,
  +o: Bool
) -> Line.Scan:
  +s = Line.scan.char(p, n, d, len, c, o)
  open(phase.of(s), n.of(s), digits.of(s), 1n+len, Bool.or(o, odd.of(s)))

law step_is:
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for +o: Bool
  {Line.scan.char(p, n, d, len, c, o) == step(p, n, d, len, c, o) : Line.Scan}

def step_is(p, n, d, len, c, o):
  shape_char(p, n, d, len, c, o)

# --- a line has no CR LF of its own ---

# whether a text holds no CR with an LF after it
def plain(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{+c, +t}:
      Bool.and(Bool.not(Bool.and(Char.is_eq(c, '\r'),
        String.starts_with(t, "\n"))), plain(t))

# --- a line too long is Long, and stays ---

law stuck:
  for t: String
  {Line.scan.text(t, Line.Long{}) == Line.Long{} : Line.Scan}

def stuck(t):
  match t:
    case SNil{}:
      {==}
    case SCon{_c, rest}:
      stuck(rest)

# Nat.is_le(k, n) holds still a successor on
law le_up:
  for k: Nat
  for n: Nat
  for e: {Nat.is_le(k, n) == True{} : Bool}
  {Nat.is_le(k, 1n+n) == True{} : Bool}

def le_up(k, n, e):
  match k n:
    case 0n _:
      {==}
    case 1n+p 0n:
      M1.eq.bit.absurd(&2, {Nat.is_le(1n+p, 1n) == True{} : Bool}, e)
    case 1n+p 1n+q:
      le_up(p, q, e)

# more than `k` before the characters, more than `k` after them
law long_end:
  for +k: Nat
  for t: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +e: {Nat.is_le(k, len) == True{} : Bool}
  {Nat.is_le(k, len.of(chars(t, open(p, n, d, len, o)))) == True{} : Bool}

def long_end(k, t, p, n, d, len, o, e):
  match t:
    case SNil{}:
      e
    case SCon{+c, rest}:
      +s = Line.scan.char(p, n, d, len, c, o)
      %Equal.sym(Line.Scan, s, step(p, n, d, len, c, o),
        step_is(p, n, d, len, c, o))
        : {Nat.is_le(k, len.of(chars(rest, _))) == True{} : Bool}
      long_end(k, rest, phase.of(s), n.of(s), digits.of(s), 1n+len,
        Bool.or(o, odd.of(s)), le_up(k, len, e))

law past:
  for k: Nat
  for n: Nat
  for e: {Nat.is_le(1n+k, n) == True{} : Bool}
  {Nat.is_lt(k, n) == True{} : Bool}

def past(k, n, e):
  match k n:
    case 0n 0n:
      M1.eq.bit.absurd(&2, {Nat.is_lt(0n, 0n) == True{} : Bool}, e)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      M1.eq.bit.absurd(&2, {Nat.is_lt(1n+p, 0n) == True{} : Bool}, e)
    case 1n+p 1n+q:
      past(p, q, e)

# `scan.end` reads a line of more than 65534 octets as Long, and so does a
# line of 65535 or more
law end_long:
  for +p: Line.Phase
  for +n: Nat
  for +len: Nat
  for e: {Nat.is_le(65536n, 1n+len) == True{} : Bool}
  {Line.scan.end(p, n, len) == Line.Long{} : Line.Scan}

def end_long(p, n, len, e):
  %Equal.sym(Bool, Nat.is_lt(65534n, len), True{}, past(65534n, len, e))
    : {Line.scan.within(_, Line.scan.ended(Line.scan.sizeless(p), n, len))
      == Line.Long{} : Line.Scan}
  {==}

# --- the run over a line and its CR LF ---

# a line held long ends as Long whatever it went on to hold
law ends_long:
  for +t: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for e: {Nat.is_le(65536n, len) == True{} : Bool}
  {end(chars(t, open(p, n, d, len, o))) == Line.Long{} : Line.Scan}

def ends_long(t, p, n, d, len, o, e):
  +f = chars(t, open(p, n, d, len, o))
  end_long(phase.of(f), n.of(f), len.of(f),
    le_up(65536n, len.of(f), long_end(65536n, t, p, n, d, len, o, e)))

# after a held CR, an octet that is no LF is read as after the CR taken
law after_held:
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +c: Char
  for el: {False{} == Nat.is_le(65536n, 1n+len) : Bool}
  for en: {False{} == Char.is_eq(c, '\n') : Bool}
  {Line.scan.octet(Line.Size{p, n, d, len, True{}, o}, c)
    == Line.scan.octet(step(p, n, d, len, '\r', o), c) : Line.Scan}

def after_held(p, n, d, len, o, c, el, en):
  %en : {Line.scan.followed(_, p, n, d, len, c, o)
    == Line.scan.octet(step(p, n, d, len, '\r', o), c) : Line.Scan}
  %el : {Line.scan.after.cr(Line.scan.within(_,
    Line.scan.char(p, n, d, len, '\r', o)), c)
    == Line.scan.octet(step(p, n, d, len, '\r', o), c) : Line.Scan}
  %Equal.sym(Line.Scan, Line.scan.char(p, n, d, len, '\r', o),
    step(p, n, d, len, '\r', o), step_is(p, n, d, len, '\r', o))
    : {Line.scan.after.cr(_, c)
      == Line.scan.octet(step(p, n, d, len, '\r', o), c) : Line.Scan}
  {==}

law end_line:
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +u: String
  for long: Bool
  for +el: {long == Nat.is_le(65536n, 1n+len) : Bool}
  {Line.scan.text(SCon{'\n', u},
      Line.scan.within(long, Line.Size{p, n, d, len, True{}, o}))
    == Line.scan.text(u, Line.scan.end(p, n, len)) : Line.Scan}

def end_line(p, n, d, len, o, u, long, el):
  match long:
    case True{}:
      %Equal.sym(Line.Scan, Line.scan.end(p, n, len), Line.Long{},
        end_long(p, n, len, Equal.sym(Bool, True{},
          Nat.is_le(65536n, 1n+len), el)))
        : {Line.scan.text(u, Line.Long{}) == Line.scan.text(u, _) : Line.Scan}
      {==}
    case False{}:
      {==}

law first_long:
  for +c: Char
  for +t: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for e: {Nat.is_le(65536n, 1n+len) == True{} : Bool}
  {end(chars(SCon{c, t}, open(p, n, d, len, o))) == Line.Long{} : Line.Scan}

def first_long(c, t, p, n, d, len, o, e):
  +s = Line.scan.char(p, n, d, len, c, o)
  %Equal.sym(Line.Scan, s, step(p, n, d, len, c, o), step_is(p, n, d, len, c, o))
    : {end(chars(t, _)) == Line.Long{} : Line.Scan}
  ends_long(t, phase.of(s), n.of(s), digits.of(s), 1n+len,
    Bool.or(o, odd.of(s)), e)

law no_nil:
  for w: String
  {Bool.not(String.starts_with.go("", w)) == False{} : Bool}

def no_nil(w):
  match w:
    case SNil{}:
      {==}
    case SCon{_h, _t}:
      {==}

law lf_first:
  for +w: String
  for lf: Bool
  for e: {Bool.not(String.starts_with.go.if("", w, lf)) == True{} : Bool}
  {False{} == lf : Bool}

def lf_first(w, lf, e):
  match lf:
    case False{}:
      {==}
    case True{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.trans(Bool, False{},
          Bool.not(String.starts_with.go("", w)), True{},
          Equal.sym(Bool, Bool.not(String.starts_with.go("", w)), False{},
            no_nil(w)), e))

# the octet after a held CR
law held_next:
  for t: String
  for +u: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +el: {False{} == Nat.is_le(65536n, 1n+len) : Bool}
  for +e: {Bool.not(String.starts_with(t, "\n")) == True{} : Bool}
  {Line.scan.text(t ++ ("\r\n" ++ u), Line.Size{p, n, d, len, True{}, o})
    == Line.scan.text(t ++ ("\r\n" ++ u), step(p, n, d, len, '\r', o))
    : Line.Scan}

def held_next(t, u, p, n, d, len, o, el, e):
  match t:
    case SNil{}:
      Equal.cong(Line.Scan, Line.Scan, x => Line.scan.text(SCon{'\n', u}, x),
        Line.scan.octet(Line.Size{p, n, d, len, True{}, o}, '\r'),
        Line.scan.octet(step(p, n, d, len, '\r', o), '\r'),
        after_held(p, n, d, len, o, '\r', el, {==}))
    case SCon{+h, +w}:
      Equal.cong(Line.Scan, Line.Scan,
        x => Line.scan.text(w ++ ("\r\n" ++ u), x),
        Line.scan.octet(Line.Size{p, n, d, len, True{}, o}, h),
        Line.scan.octet(step(p, n, d, len, '\r', o), h),
        after_held(p, n, d, len, o, h, el,
          lf_first(w, Char.is_eq(h, '\n'), e)))

law run.go:
  for +c: Char
  for +t: String
  for +u: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for long: Bool
  for +el: {long == Nat.is_le(65536n, 1n+len) : Bool}
  for cr: Bool
  for +ec: {cr == Char.is_eq(c, '\r') : Bool}
  for +ep: {plain(SCon{c, t}) == True{} : Bool}
  for ih: @+p: Line.Phase -> @+n: Nat -> @+d: Nat -> @+len: Nat ->
    @+o: Bool ->
    {Line.scan.text(t ++ ("\r\n" ++ u), open(p, n, d, len, o))
      == Line.scan.text(u, end(chars(t, open(p, n, d, len, o)))) : Line.Scan}
  {Line.scan.text(t ++ ("\r\n" ++ u), Line.scan.plain(cr, p, n, d, len, c, o))
    == Line.scan.text(u, end(chars(SCon{c, t}, open(p, n, d, len, o))))
    : Line.Scan}

def run.go(c, t, u, p, n, d, len, o, long, el, cr, ec, ep, ih):
  match long cr:
    case True{} True{}:
      %Equal.sym(Line.Scan, end(chars(SCon{c, t}, open(p, n, d, len, o))),
        Line.Long{}, first_long(c, t, p, n, d, len, o,
          Equal.sym(Bool, True{}, Nat.is_le(65536n, 1n+len), el)))
        : {Line.scan.text(t ++ ("\r\n" ++ u), Line.scan.held(p, n, d, len, o))
          == Line.scan.text(u, _) : Line.Scan}
      %el : {Line.scan.text(t ++ ("\r\n" ++ u),
        Line.scan.within(_, Line.Size{p, n, d, len, True{}, o}))
        == Line.scan.text(u, Line.Long{}) : Line.Scan}
      %Equal.sym(Line.Scan,
        Line.scan.text(t ++ ("\r\n" ++ u), Line.Long{}), Line.Long{},
        stuck(t ++ ("\r\n" ++ u)))
        : {_ == Line.scan.text(u, Line.Long{}) : Line.Scan}
      %Equal.sym(Line.Scan, Line.scan.text(u, Line.Long{}), Line.Long{},
        stuck(u))
        : {Line.Long{} == _ : Line.Scan}
      {==}
    case True{} False{}:
      %Equal.sym(Line.Scan, end(chars(SCon{c, t}, open(p, n, d, len, o))),
        Line.Long{}, first_long(c, t, p, n, d, len, o,
          Equal.sym(Bool, True{}, Nat.is_le(65536n, 1n+len), el)))
        : {Line.scan.text(t ++ ("\r\n" ++ u),
          Line.scan.more(p, n, d, len, c, o))
          == Line.scan.text(u, _) : Line.Scan}
      %el : {Line.scan.text(t ++ ("\r\n" ++ u),
        Line.scan.within(_, Line.scan.char(p, n, d, len, c, o)))
        == Line.scan.text(u, Line.Long{}) : Line.Scan}
      %Equal.sym(Line.Scan,
        Line.scan.text(t ++ ("\r\n" ++ u), Line.Long{}), Line.Long{},
        stuck(t ++ ("\r\n" ++ u)))
        : {_ == Line.scan.text(u, Line.Long{}) : Line.Scan}
      %Equal.sym(Line.Scan, Line.scan.text(u, Line.Long{}), Line.Long{},
        stuck(u))
        : {Line.Long{} == _ : Line.Scan}
      {==}
    case False{} False{}:
      %el : {Line.scan.text(t ++ ("\r\n" ++ u),
        Line.scan.within(_, Line.scan.char(p, n, d, len, c, o)))
        == Line.scan.text(u, end(chars(t, Line.scan.char(p, n, d, len, c, o))))
        : Line.Scan}
      %Equal.sym(Line.Scan, Line.scan.char(p, n, d, len, c, o),
        step(p, n, d, len, c, o), step_is(p, n, d, len, c, o))
        : {Line.scan.text(t ++ ("\r\n" ++ u), _)
          == Line.scan.text(u, end(chars(t, _))) : Line.Scan}
      +s = Line.scan.char(p, n, d, len, c, o)
      ih(phase.of(s), n.of(s), digits.of(s), 1n+len, Bool.or(o, odd.of(s)))
    case False{} True{}:
      +er = One.char_eq_true(c, '\r', Equal.sym(Bool, True{},
        Char.is_eq(c, '\r'), ec))
      +s = Line.scan.char(p, n, d, len, '\r', o)
      %el : {Line.scan.text(t ++ ("\r\n" ++ u),
        Line.scan.within(_, Line.Size{p, n, d, len, True{}, o}))
        == Line.scan.text(u, end(chars(t, Line.scan.char(p, n, d, len, c, o))))
        : Line.Scan}
      %Equal.sym(Char, c, '\r', er)
        : {Line.scan.text(t ++ ("\r\n" ++ u),
          Line.Size{p, n, d, len, True{}, o})
          == Line.scan.text(u,
            end(chars(t, Line.scan.char(p, n, d, len, _, o)))) : Line.Scan}
      %Equal.sym(Line.Scan, s, step(p, n, d, len, '\r', o),
        step_is(p, n, d, len, '\r', o))
        : {Line.scan.text(t ++ ("\r\n" ++ u),
          Line.Size{p, n, d, len, True{}, o})
          == Line.scan.text(u, end(chars(t, _))) : Line.Scan}
      Equal.trans(Line.Scan,
        Line.scan.text(t ++ ("\r\n" ++ u), Line.Size{p, n, d, len, True{}, o}),
        Line.scan.text(t ++ ("\r\n" ++ u), step(p, n, d, len, '\r', o)),
        Line.scan.text(u, end(chars(t, step(p, n, d, len, '\r', o)))),
        held_next(t, u, p, n, d, len, o, el, M1.eq.and.left(
          Bool.not(String.starts_with(t, "\n")), plain(t),
          Equal.trans(Bool,
            Bool.and(Bool.not(String.starts_with(t, "\n")), plain(t)),
            plain(SCon{c, t}), True{},
            Equal.cong(Bool, Bool, x => Bool.and(Bool.not(Bool.and(x,
              String.starts_with(t, "\n"))), plain(t)), True{},
              Char.is_eq(c, '\r'), ec), ep))),
        ih(phase.of(s), n.of(s), digits.of(s), 1n+len, Bool.or(o, odd.of(s))))

# LAW: a line and its CR LF leave what `scan.end` makes of its characters
law run:
  for s: String
  for +u: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +ep: {plain(s) == True{} : Bool}
  {Line.scan.text(s ++ ("\r\n" ++ u), open(p, n, d, len, o))
    == Line.scan.text(u, end(chars(s, open(p, n, d, len, o)))) : Line.Scan}

def run(s, u, p, n, d, len, o, ep):
  match s:
    case SNil{}:
      end_line(p, n, d, len, o, u, Nat.is_le(65536n, 1n+len), {==})
    case SCon{+c, +t}:
      run.go(c, t, u, p, n, d, len, o, Nat.is_le(65536n, 1n+len), {==},
        Char.is_eq(c, '\r'), {==}, ep,
        +p2 => +n2 => +d2 => +l2 => +o2 => run(t, u, p2, n2, d2, l2, o2,
          M1.eq.and.right(Bool.not(Bool.and(Char.is_eq(c, '\r'),
            String.starts_with(t, "\n"))), plain(t), ep)))
