# the places today's reading cuts a chunked body at: the first CR LF CR LF of a
# trailer section, as `divide` and `String.contains` find it, and as the
# machine does; and a line cut at its CR LF holds none
import Base
import ../../src/http.bend as Http
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./EqualMeansOne.bend as One
import ./LoopsAreWalks.bend as L
import ./WalksOverAppendedText.bend as W
import ./CutBackTogether.bend as Cut
import ./ChunkTrailer.bend as T
import ./ChunkLineRun.bend as Run

def blank() -> String:
  "\r\n\r\n"

def at.on(here: Bool, rest: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match here:
    case True{}:
      Some{0n}
    case False{}:
      T.later(rest(Unit{}))

# where the first CR LF CR LF starts
def at(s: String) -> Maybe<&2, Nat>:
  match s:
    case SNil{}:
      None{}
    case SCon{+c, +t}:
      at.on(String.starts_with(SCon{c, t}, blank()), _u => at(t))

# a text that does not start there: found one on, if at all
law skip:
  for +c: Char
  for +t: String
  for here: Bool
  for e: {here == False{} : Bool}
  {at.on(here, _u => at(t)) == T.later(at(t)) : Maybe<&2, Nat>}

def skip(c, t, here, e):
  match here:
    case True{}:
      M1.eq.bit.absurd(&2, {Some{0n} == T.later(at(t)) : Maybe<&2, Nat>},
        Equal.sym(Bool, True{}, False{}, e))
    case False{}:
      {==}

law no_cr:
  for +c: Char
  for +t: String
  for e: {Char.is_eq(c, '\r') == False{} : Bool}
  {at(SCon{c, t}) == T.later(at(t)) : Maybe<&2, Nat>}

def no_cr(c, t, e):
  skip(c, t, String.starts_with(SCon{c, t}, blank()),
    Equal.cong(Bool, Bool, x => String.starts_with.go.if("\n\r\n", t, x),
      Char.is_eq(c, '\r'), False{}, e))

law no_lf:
  for +c: Char
  for +t: String
  for e: {Char.is_eq(c, '\n') == False{} : Bool}
  {at(SCon{'\r', SCon{c, t}}) == T.later(at(SCon{c, t})) : Maybe<&2, Nat>}

def no_lf(c, t, e):
  skip('\r', SCon{c, t}, String.starts_with(SCon{'\r', SCon{c, t}}, blank()),
    Equal.cong(Bool, Bool, x => String.starts_with.go.if("\r\n", t, x),
      Char.is_eq(c, '\n'), False{}, e))

law no_cr2:
  for +c: Char
  for +t: String
  for e: {Char.is_eq(c, '\r') == False{} : Bool}
  {at(SCon{'\r', SCon{'\n', SCon{c, t}}})
    == T.later(at(SCon{'\n', SCon{c, t}})) : Maybe<&2, Nat>}

def no_cr2(c, t, e):
  skip('\r', SCon{'\n', SCon{c, t}},
    String.starts_with(SCon{'\r', SCon{'\n', SCon{c, t}}}, blank()),
    Equal.cong(Bool, Bool, x => String.starts_with.go.if("\n", t, x),
      Char.is_eq(c, '\r'), False{}, e))

law no_lf2:
  for +c: Char
  for +t: String
  for e: {Char.is_eq(c, '\n') == False{} : Bool}
  {at(SCon{'\r', SCon{'\n', SCon{'\r', SCon{c, t}}}})
    == T.later(at(SCon{'\n', SCon{'\r', SCon{c, t}}})) : Maybe<&2, Nat>}

def no_lf2(c, t, e):
  skip('\r', SCon{'\n', SCon{'\r', SCon{c, t}}},
    String.starts_with(SCon{'\r', SCon{'\n', SCon{'\r', SCon{c, t}}}},
      blank()),
    Equal.cong(Bool, Bool, x => String.starts_with.go.if("", t, x),
      Char.is_eq(c, '\n'), False{}, e))

# a text that starts with it
law here:
  for +t: String
  {at(SCon{'\r', SCon{'\n', SCon{'\r', SCon{'\n', t}}}}) == Some{0n}
    : Maybe<&2, Nat>}

def here(t):
  Equal.cong(Bool, Maybe<&2, Nat>,
    x => at.on(x, _u => at(SCon{'\n', SCon{'\r', SCon{'\n', t}}})),
    String.starts_with.go("", t), True{}, M1.eq.starts_nil(t))

# --- the machine finds it where it stands ---

type Matched is Data:
  None0{}
  Cr1{}
  Lf2{}
  Cr3{}

def before(k: Matched, t: String) -> String:
  match k:
    case None0{}:
      t
    case Cr1{}:
      SCon{'\r', t}
    case Lf2{}:
      SCon{'\r', SCon{'\n', t}}
    case Cr3{}:
      SCon{'\r', SCon{'\n', SCon{'\r', t}}}

def num(k: Matched) -> Nat:
  match k:
    case None0{}:
      0n
    case Cr1{}:
      1n
    case Lf2{}:
      2n
    case Cr3{}:
      3n

# the place of its start, counted as the place of its end
def from(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  T.more(3n, m)

law from.later:
  for m: Maybe<&2, Nat>
  {from(T.later(m)) == T.later(from(m)) : Maybe<&2, Nat>}

def from.later(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

# the state of the claim
def Claim(k: Matched, +t: String) -> Data:
  {from(at(before(k, t))) == T.more(num(k), T.ends(t, num(k)))
    : Maybe<&2, Nat>}

# one octet: found one on, on both sides
law onward:
  for +n: Nat
  for +x: Maybe<&2, Nat>
  for +y: Maybe<&2, Nat>
  for +z: Maybe<&2, Nat>
  for +w: Maybe<&2, Nat>
  for e1: {x == T.later(y) : Maybe<&2, Nat>}
  for e2: {from(y) == z : Maybe<&2, Nat>}
  for e3: {T.later(z) == w : Maybe<&2, Nat>}
  {from(x) == w : Maybe<&2, Nat>}

def onward(n, x, y, z, w, e1, e2, e3):
  Equal.trans(Maybe<&2, Nat>, from(x), from(T.later(y)), w,
    Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => from(v), x, T.later(y), e1),
    Equal.trans(Maybe<&2, Nat>, from(T.later(y)), T.later(from(y)), w,
      from.later(y),
      Equal.trans(Maybe<&2, Nat>, T.later(from(y)), T.later(z), w,
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => T.later(v), from(y), z,
          e2), e3)))

# the counts of the two sides, a step apart
law count:
  for k: Matched
  for m: Maybe<&2, Nat>
  {T.later(T.more(0n, m)) == T.more(0n, T.later(m)) : Maybe<&2, Nat>}

def count(_k, m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law one:
  for m: Maybe<&2, Nat>
  {T.more(1n, T.later(m)) == T.more(2n, m) : Maybe<&2, Nat>}

def one(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law two:
  for m: Maybe<&2, Nat>
  {T.more(2n, T.later(m)) == T.more(3n, m) : Maybe<&2, Nat>}

def two(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law up0:
  for m: Maybe<&2, Nat>
  {T.later(T.more(0n, m)) == T.more(1n, m) : Maybe<&2, Nat>}

def up0(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law up1:
  for m: Maybe<&2, Nat>
  {T.later(T.more(1n, m)) == T.more(1n, T.later(m)) : Maybe<&2, Nat>}

def up1(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law back2:
  for m: Maybe<&2, Nat>
  {T.later(T.later(T.later(T.more(0n, m)))) == T.more(2n, T.later(m))
    : Maybe<&2, Nat>}

def back2(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law back1:
  for m: Maybe<&2, Nat>
  {T.later(T.later(T.more(0n, m))) == T.more(1n, T.later(m))
    : Maybe<&2, Nat>}

def back1(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law back3:
  for m: Maybe<&2, Nat>
  {T.later(T.later(T.later(T.later(T.more(0n, m))))) == T.more(3n, T.later(m))
    : Maybe<&2, Nat>}

def back3(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law back13:
  for m: Maybe<&2, Nat>
  {T.later(T.later(T.later(T.more(1n, m)))) == T.more(3n, T.later(m))
    : Maybe<&2, Nat>}

def back13(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

# what a character is to the pattern
type Sign is Data:
  Cr{}
  Lf{}
  Ink{}

def sign.lf(lf: Bool) -> Sign:
  match lf:
    case True{}:
      Lf{}
    case False{}:
      Ink{}

def sign.of(cr: Bool, lf: Bool) -> Sign:
  match cr:
    case True{}:
      Cr{}
    case False{}:
      sign.lf(lf)

def Is(+c: Char, s: Sign) -> Type:
  match s:
    case Cr{}:
      {c == '\r' : Char}
    case Lf{}:
      {c == '\n' : Char}
    case Ink{}:
      {Char.is_eq(c, '\r') == False{} : Bool}
      & {Char.is_eq(c, '\n') == False{} : Bool}

law says.lf:
  for +c: Char
  for lf: Bool
  for +e: {Char.is_eq(c, '\n') == lf : Bool}
  for er: {Char.is_eq(c, '\r') == False{} : Bool}
  Is(c, sign.lf(lf))

def says.lf(c, lf, e, er):
  match lf:
    case True{}:
      One.char_eq_true(c, '\n', e)
    case False{}:
      (er, e)

law says.of:
  for +c: Char
  for cr: Bool
  for +e: {Char.is_eq(c, '\r') == cr : Bool}
  Is(c, sign.of(cr, Char.is_eq(c, '\n')))

def says.of(c, cr, e):
  match cr:
    case True{}:
      One.char_eq_true(c, '\r', e)
    case False{}:
      says.lf(c, Char.is_eq(c, '\n'), {==}, e)

def sign(+c: Char) -> Sign:
  sign.of(Char.is_eq(c, '\r'), Char.is_eq(c, '\n'))

def some(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_j}:
      True{}

def value(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{j}:
      j

law zero:
  for m: Maybe<&2, Nat>
  {T.more(0n, T.later(m)) == T.more(1n, m) : Maybe<&2, Nat>}

def zero(m):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law thrice:
  for x: Maybe<&2, Nat>
  for m: Maybe<&2, Nat>
  for e: {from(x) == T.more(1n, m) : Maybe<&2, Nat>}
  {from(T.later(T.later(T.later(x)))) == T.more(3n, T.later(m))
    : Maybe<&2, Nat>}

def thrice(x, m, e):
  match x m:
    case None{} None{}:
      {==}
    case None{} Some{_j}:
      M1.eq.bit.absurd(&2, {None{} == T.more(3n, T.later(Some{_j}))
        : Maybe<&2, Nat>}, Equal.cong(Maybe<&2, Nat>, Bool, v => some(v),
          None{}, T.more(1n, Some{_j}), e))
    case Some{i} None{}:
      M1.eq.bit.absurd(&2, {from(T.later(T.later(T.later(Some{i}))))
        == None{} : Maybe<&2, Nat>}, Equal.sym(Bool, True{}, False{},
          Equal.cong(Maybe<&2, Nat>, Bool, v => some(v), from(Some{i}),
            None{}, e)))
    case Some{+i} Some{+j}:
      Equal.cong(Nat, Maybe<&2, Nat>, v => Some{3n+v}, 3n+i, 1n+j,
        Equal.cong(Maybe<&2, Nat>, Nat, v => value(v), from(Some{i}),
          T.more(1n, Some{j}), e))

# a CR after each of the matched
law step.cr:
  for k: Matched
  for +t: String
  for +ih0: Claim(None0{}, t)
  for +ih1: Claim(Cr1{}, t)
  for +ih3: Claim(Cr3{}, t)
  Claim(k, SCon{'\r', t})

def step.cr(k, t, ih0, ih1, ih3):
  match k:
    case None0{}:
      %Equal.sym(Maybe<&2, Nat>, T.more(0n, T.later(T.ends(t, 1n))),
        T.more(1n, T.ends(t, 1n)), zero(T.ends(t, 1n)))
        : {from(at(SCon{'\r', t})) == _ : Maybe<&2, Nat>}
      ih1
    case Cr1{}:
      onward(0n, at(SCon{'\r', SCon{'\r', t}}), at(SCon{'\r', t}),
        T.more(1n, T.ends(t, 1n)), T.more(1n, T.later(T.ends(t, 1n))),
        {==}, ih1, up1(T.ends(t, 1n)))
    case Lf2{}:
      %Equal.sym(Maybe<&2, Nat>, T.more(2n, T.later(T.ends(t, 3n))),
        T.more(3n, T.ends(t, 3n)), two(T.ends(t, 3n)))
        : {from(at(SCon{'\r', SCon{'\n', SCon{'\r', t}}})) == _
          : Maybe<&2, Nat>}
      ih3
    case Cr3{}:
      +x = at(SCon{'\r', t})
      %Equal.sym(Maybe<&2, Nat>, at(SCon{'\r', SCon{'\n', SCon{'\r',
        SCon{'\r', t}}}}), T.later(T.later(T.later(x))), {==})
        : {from(_) == T.more(3n, T.later(T.ends(t, 1n))) : Maybe<&2, Nat>}
      thrice(x, T.ends(t, 1n), ih1)

# one, two and three places on, whatever was found
law quad1:
  for x: Maybe<&2, Nat>
  for m: Maybe<&2, Nat>
  for e: {from(x) == T.more(0n, m) : Maybe<&2, Nat>}
  {from(T.later(T.later(x))) == T.more(1n, T.later(m))
    : Maybe<&2, Nat>}

def quad1(x, m, e):
  match x m:
    case None{} None{}:
      {==}
    case None{} Some{+j}:
      M1.eq.bit.absurd(&2, {from(T.later(T.later(None{})))
          == T.more(1n, T.later(Some{j})) : Maybe<&2, Nat>},
        Equal.cong(Maybe<&2, Nat>, Bool, v => some(v), None{},
          T.more(0n, Some{j}), e))
    case Some{+i} None{}:
      M1.eq.bit.absurd(&2, {from(T.later(T.later(Some{i})))
          == T.more(1n, T.later(None{})) : Maybe<&2, Nat>},
        Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Nat>, Bool,
          v => some(v), from(Some{i}), None{}, e)))
    case Some{+i} Some{+j}:
      Equal.cong(Nat, Maybe<&2, Nat>, v => Some{2n+v}, 3n+i, j,
        Equal.cong(Maybe<&2, Nat>, Nat, v => value(v), from(Some{i}),
          T.more(0n, Some{j}), e))

law quad2:
  for x: Maybe<&2, Nat>
  for m: Maybe<&2, Nat>
  for e: {from(x) == T.more(0n, m) : Maybe<&2, Nat>}
  {from(T.later(T.later(T.later(x)))) == T.more(2n, T.later(m))
    : Maybe<&2, Nat>}

def quad2(x, m, e):
  match x m:
    case None{} None{}:
      {==}
    case None{} Some{+j}:
      M1.eq.bit.absurd(&2, {from(T.later(T.later(T.later(None{}))))
          == T.more(2n, T.later(Some{j})) : Maybe<&2, Nat>},
        Equal.cong(Maybe<&2, Nat>, Bool, v => some(v), None{},
          T.more(0n, Some{j}), e))
    case Some{+i} None{}:
      M1.eq.bit.absurd(&2, {from(T.later(T.later(T.later(Some{i}))))
          == T.more(2n, T.later(None{})) : Maybe<&2, Nat>},
        Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Nat>, Bool,
          v => some(v), from(Some{i}), None{}, e)))
    case Some{+i} Some{+j}:
      Equal.cong(Nat, Maybe<&2, Nat>, v => Some{3n+v}, 3n+i, j,
        Equal.cong(Maybe<&2, Nat>, Nat, v => value(v), from(Some{i}),
          T.more(0n, Some{j}), e))

law quad3:
  for x: Maybe<&2, Nat>
  for m: Maybe<&2, Nat>
  for e: {from(x) == T.more(0n, m) : Maybe<&2, Nat>}
  {from(T.later(T.later(T.later(T.later(x))))) == T.more(3n, T.later(m))
    : Maybe<&2, Nat>}

def quad3(x, m, e):
  match x m:
    case None{} None{}:
      {==}
    case None{} Some{+j}:
      M1.eq.bit.absurd(&2, {from(T.later(T.later(T.later(T.later(None{})))))
          == T.more(3n, T.later(Some{j})) : Maybe<&2, Nat>},
        Equal.cong(Maybe<&2, Nat>, Bool, v => some(v), None{},
          T.more(0n, Some{j}), e))
    case Some{+i} None{}:
      M1.eq.bit.absurd(&2, {from(T.later(T.later(T.later(T.later(Some{i})))))
          == T.more(3n, T.later(None{})) : Maybe<&2, Nat>},
        Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Nat>, Bool,
          v => some(v), from(Some{i}), None{}, e)))
    case Some{+i} Some{+j}:
      Equal.cong(Nat, Maybe<&2, Nat>, v => Some{4n+v}, 3n+i, j,
        Equal.cong(Maybe<&2, Nat>, Nat, v => value(v), from(Some{i}),
          T.more(0n, Some{j}), e))

# --- every text ---

# the claim for each count of matched octets
def All(+t: String) -> Type:
  Claim(None0{}, t) & Claim(Cr1{}, t) & Claim(Lf2{}, t) & Claim(Cr3{}, t)

# a line feed after each of the matched
law step.lf:
  for +t: String
  for +ih0: Claim(None0{}, t)
  for +ih2: Claim(Lf2{}, t)
  All(SCon{'\n', t})

def step.lf(t, ih0, ih2):
  +x = at(t)
  +m = T.ends(t, 0n)
  +n = T.ends(t, 2n)
  (onward(0n, at(SCon{'\n', t}), x, T.more(0n, m), T.more(0n, T.later(m)),
      {==}, ih0, count(None0{}, m)),
    Equal.trans(Maybe<&2, Nat>, from(at(SCon{'\r', SCon{'\n', t}})),
      T.more(2n, n), T.more(1n, T.later(n)), ih2,
      Equal.sym(Maybe<&2, Nat>, T.more(1n, T.later(n)), T.more(2n, n),
        one(n))),
    quad2(x, m, ih0),
    Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => from(v),
      at(SCon{'\r', SCon{'\n', SCon{'\r', SCon{'\n', t}}}}), Some{0n},
      here(t)))

# an octet that is neither sets the count back
law after.ink:
  for k: Matched
  for +c: Char
  for +e1: {Char.is_eq(c, '\r') == False{} : Bool}
  for +e2: {Char.is_eq(c, '\n') == False{} : Bool}
  {T.after(num(k), c) == 0n : Nat}

def after.none(
  +c: Char,
  hit: Bool,
  matched: Nat,
  e1: {Char.is_eq(c, '\r') == False{} : Bool},
  e: {hit == False{} : Bool}
) -> {Line.scan.next(hit, matched, c) == 0n : Nat}:
  match hit:
    case True{}:
      M1.eq.bit.absurd(&2, {1n+matched == 0n : Nat},
        Equal.sym(Bool, True{}, False{}, e))
    case False{}:
      Equal.cong(Bool, Nat, b => Line.scan.again(b), Char.is_eq(c, '\r'),
        False{}, e1)

def after.ink(k, c, e1, e2):
  match k:
    case None0{}:
      after.none(c, Char.is_eq(c, '\r'), 0n, e1, e1)
    case Cr1{}:
      after.none(c, Char.is_eq(c, '\n'), 1n, e1, e2)
    case Lf2{}:
      after.none(c, Char.is_eq(c, '\r'), 2n, e1, e1)
    case Cr3{}:
      after.none(c, Char.is_eq(c, '\n'), 3n, e1, e2)

law ends.ink:
  for k: Matched
  for +t: String
  for +c: Char
  for +e1: {Char.is_eq(c, '\r') == False{} : Bool}
  for +e2: {Char.is_eq(c, '\n') == False{} : Bool}
  {T.ends(SCon{c, t}, num(k)) == T.later(T.ends(t, 0n)) : Maybe<&2, Nat>}

def ends.ink(k, t, c, e1, e2):
  %Equal.sym(Nat, T.after(num(k), c), 0n, after.ink(k, c, e1, e2))
    : {T.ends.on(Nat.is_eq(_, 4n), _u => T.ends(t, _))
      == T.later(T.ends(t, 0n)) : Maybe<&2, Nat>}
  {==}

# the claim, from the same with one octet taken as unmatched
law ink.close:
  for k: Matched
  for +t: String
  for +c: Char
  for +e1: {Char.is_eq(c, '\r') == False{} : Bool}
  for +e2: {Char.is_eq(c, '\n') == False{} : Bool}
  for e: {from(at(before(k, SCon{c, t})))
    == T.more(num(k), T.later(T.ends(t, 0n))) : Maybe<&2, Nat>}
  Claim(k, SCon{c, t})

def ink.close(k, t, c, e1, e2, e):
  Equal.trans(Maybe<&2, Nat>, from(at(before(k, SCon{c, t}))),
    T.more(num(k), T.later(T.ends(t, 0n))),
    T.more(num(k), T.ends(SCon{c, t}, num(k))), e,
    Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => T.more(num(k), v),
      T.later(T.ends(t, 0n)), T.ends(SCon{c, t}, num(k)),
      Equal.sym(Maybe<&2, Nat>, T.ends(SCon{c, t}, num(k)),
        T.later(T.ends(t, 0n)), ends.ink(k, t, c, e1, e2))))

# any other octet after each of the matched
law step.ink:
  for +t: String
  for +c: Char
  for +e1: {Char.is_eq(c, '\r') == False{} : Bool}
  for +e2: {Char.is_eq(c, '\n') == False{} : Bool}
  for +ih0: Claim(None0{}, t)
  All(SCon{c, t})

def step.ink(t, c, e1, e2, ih0):
  +x = at(t)
  +m = T.ends(t, 0n)
  +x1 = T.later(x)
  +x2 = T.later(x1)
  +x3 = T.later(x2)
  +x4 = T.later(x3)
  +s1 = {no_cr(c, t, e1) : {at(SCon{c, t}) == x1 : Maybe<&2, Nat>}}
  (ink.close(None0{}, t, c, e1, e2,
      onward(0n, at(SCon{c, t}), x, T.more(0n, m), T.more(0n, T.later(m)),
        s1, ih0, count(None0{}, m))),
    ink.close(Cr1{}, t, c, e1, e2,
      Equal.trans(Maybe<&2, Nat>, from(at(SCon{'\r', SCon{c, t}})), from(x2),
        T.more(1n, T.later(m)),
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => from(v),
          at(SCon{'\r', SCon{c, t}}), x2,
          Equal.trans(Maybe<&2, Nat>, at(SCon{'\r', SCon{c, t}}),
            T.later(at(SCon{c, t})), x2, no_lf(c, t, e2),
            Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => T.later(v),
              at(SCon{c, t}), x1, s1))),
        quad1(x, m, ih0))),
    ink.close(Lf2{}, t, c, e1, e2,
      Equal.trans(Maybe<&2, Nat>,
        from(at(SCon{'\r', SCon{'\n', SCon{c, t}}})), from(x3),
        T.more(2n, T.later(m)),
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => from(v),
          at(SCon{'\r', SCon{'\n', SCon{c, t}}}), x3,
          Equal.trans(Maybe<&2, Nat>,
            at(SCon{'\r', SCon{'\n', SCon{c, t}}}),
            T.later(at(SCon{'\n', SCon{c, t}})), x3, no_cr2(c, t, e1),
            Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>,
              v => T.later(T.later(v)), at(SCon{c, t}), x1, s1))),
        quad2(x, m, ih0))),
    ink.close(Cr3{}, t, c, e1, e2,
      Equal.trans(Maybe<&2, Nat>,
        from(at(SCon{'\r', SCon{'\n', SCon{'\r', SCon{c, t}}}})), from(x4),
        T.more(3n, T.later(m)),
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => from(v),
          at(SCon{'\r', SCon{'\n', SCon{'\r', SCon{c, t}}}}), x4,
          Equal.trans(Maybe<&2, Nat>,
            at(SCon{'\r', SCon{'\n', SCon{'\r', SCon{c, t}}}}),
            T.later(at(SCon{'\n', SCon{'\r', SCon{c, t}}})), x4,
            no_lf2(c, t, e2),
            Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>,
              v => T.later(T.later(v)), at(SCon{'\r', SCon{c, t}}), x2,
              Equal.trans(Maybe<&2, Nat>, at(SCon{'\r', SCon{c, t}}),
                T.later(at(SCon{c, t})), x2, no_lf(c, t, e2),
                Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => T.later(v),
                  at(SCon{c, t}), x1, s1))))),
        quad3(x, m, ih0))))

law find.sign:
  for s: Sign
  for +c: Char
  for +t: String
  for e: Is(c, s)
  for +ih0: Claim(None0{}, t)
  for +ih1: Claim(Cr1{}, t)
  for +ih2: Claim(Lf2{}, t)
  for +ih3: Claim(Cr3{}, t)
  All(SCon{c, t})

def find.sign(s, c, t, e, ih0, ih1, ih2, ih3):
  match s:
    case Cr{}:
      %Equal.sym(Char, c, '\r', e) : All(SCon{_, t})
      (step.cr(None0{}, t, ih0, ih1, ih3), step.cr(Cr1{}, t, ih0, ih1, ih3),
        step.cr(Lf2{}, t, ih0, ih1, ih3), step.cr(Cr3{}, t, ih0, ih1, ih3))
    case Lf{}:
      %Equal.sym(Char, c, '\n', e) : All(SCon{_, t})
      step.lf(t, ih0, ih2)
    case Ink{}:
      (e1, e2) = e
      step.ink(t, c, e1, e2, ih0)

law find.step:
  for +c: Char
  for +t: String
  for ih: All(t)
  All(SCon{c, t})

def find.step(c, t, ih):
  (ih0, r1) = ih
  (ih1, r2) = r1
  (ih2, ih3) = r2
  find.sign(sign(c), c, t, says.of(c, Char.is_eq(c, '\r'), {==}), ih0, ih1,
    ih2, ih3)

# the machine finds the section's end where the text has it
law find:
  for t: String
  All(t)

def find(t):
  match t:
    case SNil{}:
      ({==}, {==}, {==}, {==})
    case SCon{+c, +rest}:
      find.step(c, rest, find(rest))

law pick.lf2:
  for +t: String
  for a: All(t)
  Claim(Lf2{}, t)

def pick.lf2(t, a):
  (_c0, r1) = a
  (_c1, r2) = r1
  (c2, _c3) = r2
  c2

# the claim with a CR LF matched already
law find.lf2:
  for +t: String
  Claim(Lf2{}, t)

def find.lf2(t):
  pick.lf2(t, find(t))
