# proofs of laws/DecimalsReadUpTo13Digits.bend
import Base
import ../src/http.bend as Http
import ../laws/DecimalsReadUpTo13Digits.bend as Laws
import ../laws/defs/Decimal.bend as Dec
import ./lemmas/EqualMeansOne.bend as One

# a value when it is one that is read
def fin(b: Bool, n: Nat) -> Maybe<&2, Nat>:
  match b:
    case False{}:
      None{}
    case True{}:
      Some{n}

law and_false:
  for a: Bool
  {Bool.and(a, False{}) == False{} : Bool}

def and_false(a):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

# --- the digits in turn ---

law go_out:
  for t: String
  for +acc: Nat
  {Http.digits.go(t, acc, 0n) == None{} : Maybe<&2, Nat>}

def go_out(t, acc):
  match t:
    case SNil{}:
      {==}
    case SCon{h, u}:
      {==}

law go_last.arm:
  for +t: String
  for +v: Nat
  for +w: Nat
  for d: Bool
  {Http.digits.step(d, _u => Http.digits.go(t, v, 0n))
    == fin(Bool.and(Bool.and(d, Dec.all(t)), False{}), w) : Maybe<&2, Nat>}

def go_last.arm(t, v, w, d):
  match d:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Maybe<&2, Nat>, Http.digits.go(t, v, 0n), None{},
        fin(Bool.and(Dec.all(t), False{}), w), go_out(t, v),
        Equal.sym(Maybe<&2, Nat>, fin(Bool.and(Dec.all(t), False{}), w), None{},
          Equal.cong(Bool, Maybe<&2, Nat>, b => fin(b, w),
            Bool.and(Dec.all(t), False{}), False{}, and_false(Dec.all(t)))))

law go_more.arm:
  for +t: String
  for +v: Nat
  for +j: Nat
  for d: Bool
  for ih: {Http.digits.go(t, v, 1n+j)
    == fin(Bool.and(Dec.all(t), Nat.is_le(String.length(t), j)),
      Dec.value(t, v)) : Maybe<&2, Nat>}
  {Http.digits.step(d, _u => Http.digits.go(t, v, 1n+j))
    == fin(Bool.and(Bool.and(d, Dec.all(t)), Nat.is_le(String.length(t), j)),
      Dec.value(t, v)) : Maybe<&2, Nat>}

def go_more.arm(t, v, j, d, ih):
  match d:
    case False{}:
      {==}
    case True{}:
      ih

# the reader takes a text of digits that fits as its value, and no other
law go_is:
  for s: String
  for +acc: Nat
  for k: Nat
  {Http.digits.go(s, acc, 1n+k)
    == fin(Bool.and(Dec.all(s), Nat.is_le(String.length(s), k)),
      Dec.value(s, acc)) : Maybe<&2, Nat>}

def go_is(s, acc, k):
  match s k:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+j:
      {==}
    case SCon{+h, +t} 0n:
      +v = Nat.add(Nat.mul(acc, 10n), U32.to_nat(Http.digits.val(h)))
      go_last.arm(t, v, Dec.value(t, v), U32.is_lt(Http.digits.val(h), 10))
    case SCon{+h, +t} 1n+i:
      +j = i
      +v = Nat.add(Nat.mul(acc, 10n), U32.to_nat(Http.digits.val(h)))
      go_more.arm(t, v, j, U32.is_lt(Http.digits.val(h), 10), go_is(t, v, j))

# --- leading zeros ---

law bare_same.arm:
  for +h: Char
  for +t: String
  for zero: Bool
  for +n: Nat
  for e: {zero == Char.is_eq(h, '0') : Bool}
  for ih: {fin(Bool.and(Dec.all(t), Nat.is_le(String.length(Http.zeros.bare(t)),
    n)), Dec.value(t, 0n)) == Http.digits.go(Http.zeros.bare(t), 0n, 1n+n)
    : Maybe<&2, Nat>}
  {fin(Bool.and(Dec.all(SCon{h, t}), Nat.is_le(String.length(
    Http.zeros.bare.at(zero, h, t, _u => Http.zeros.bare(t))), n)),
    Dec.value(SCon{h, t}, 0n))
    == Http.digits.go(Http.zeros.bare.at(zero, h, t, _u => Http.zeros.bare(t)),
      0n, 1n+n) : Maybe<&2, Nat>}

def bare_same.arm(h, t, zero, n, e, ih):
  match zero:
    case False{}:
      Equal.sym(Maybe<&2, Nat>, Http.digits.go(SCon{h, t}, 0n, 1n+n),
        fin(Bool.and(Dec.all(SCon{h, t}), Nat.is_le(String.length(SCon{h, t}),
          n)), Dec.value(SCon{h, t}, 0n)), go_is(SCon{h, t}, 0n, n))
    case True{}:
      Equal.trans(Maybe<&2, Nat>,
        fin(Bool.and(Dec.all(SCon{h, t}), Nat.is_le(String.length(
          Http.zeros.bare(t)), n)), Dec.value(SCon{h, t}, 0n)),
        fin(Bool.and(Dec.all(SCon{'0', t}), Nat.is_le(String.length(
          Http.zeros.bare(t)), n)), Dec.value(SCon{'0', t}, 0n)),
        Http.digits.go(Http.zeros.bare(t), 0n, 1n+n),
        Equal.cong(Char, Maybe<&2, Nat>,
          c => fin(Bool.and(Dec.all(SCon{c, t}), Nat.is_le(String.length(
            Http.zeros.bare(t)), n)), Dec.value(SCon{c, t}, 0n)), h, '0',
          One.char_eq_true(h, '0', Equal.sym(Bool, True{}, Char.is_eq(h, '0'),
            e))),
        ih)

# a text and what is left without its leading zeros are one number
law bare_same:
  for s: String
  for +n: Nat
  {fin(Bool.and(Dec.all(s), Nat.is_le(String.length(Http.zeros.bare(s)), n)),
    Dec.value(s, 0n)) == Http.digits.go(Http.zeros.bare(s), 0n, 1n+n)
    : Maybe<&2, Nat>}

def bare_same(s, n):
  match s:
    case SNil{}:
      Equal.sym(Maybe<&2, Nat>, Http.digits.go("", 0n, 1n+n),
        fin(Nat.is_le(0n, n), 0n), go_is("", 0n, n))
    case SCon{+h, +t}:
      bare_same.arm(h, t, Char.is_eq(h, '0'), n, {==}, bare_same(t, n))

law read_is:
  for +s: String
  {Http.digits.read(s) == fin(Dec.number(s), Dec.value(s, 0n))
    : Maybe<&2, Nat>}

def read_is(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.sym(Maybe<&2, Nat>,
        fin(Dec.number(SCon{h, t}), Dec.value(SCon{h, t}, 0n)),
        Http.digits.read(SCon{h, t}), bare_same(SCon{h, t}, 13n))

law read_when:
  for +s: String
  for +b: Bool
  for e: {b == Dec.number(s) : Bool}
  {Http.digits.read(s) == fin(b, Dec.value(s, 0n)) : Maybe<&2, Nat>}

def read_when(s, b, e):
  Equal.trans(Maybe<&2, Nat>, Http.digits.read(s),
    fin(Dec.number(s), Dec.value(s, 0n)), fin(b, Dec.value(s, 0n)), read_is(s),
    Equal.cong(Bool, Maybe<&2, Nat>, x => fin(x, Dec.value(s, 0n)),
      Dec.number(s), b, Equal.sym(Bool, b, Dec.number(s), e)))

def Laws.read_number(s, e):
  read_when(s, True{}, e)

def Laws.read_other(s, e):
  read_when(s, False{}, e)
