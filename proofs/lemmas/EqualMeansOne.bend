# two values that compare equal are one value: bits, words, code points,
# chars, strings and naturals. Base states no such fact. The first five are
# ez's (its src/check/str.bend).
import Base
import ./BaseEqualities.bend as M

# the type that is empty exactly where a comparison answered EQ
def cmp.emp(ans: Cmp) -> Type:
  match ans:
    case LT{}:
      Unit
    case EQ{}:
      Empty
    case GT{}:
      Unit

def cmp.lt(eq: {LT{} == EQ{} : Cmp}) -> Empty:
  %eq : cmp.emp(_)
  Unit{}

def cmp.gt(eq: {GT{} == EQ{} : Cmp}) -> Empty:
  %eq : cmp.emp(_)
  Unit{}

# LAW: a comparison that reads as equal is EQ
law cmp_is_eq:
  for c: Cmp
  for e: {Cmp.is_eq(c) == True{} : Bool}
  {c == EQ{} : Cmp}

# the two other answers read as False
def cmp_is_eq(c, e):
  match c:
    case LT{}:
      M.eq.bit.absurd(&2, {LT{} == EQ{} : Cmp}, e)
    case EQ{}:
      {==}
    case GT{}:
      M.eq.bit.absurd(&2, {GT{} == EQ{} : Cmp}, e)

# LAW: two bits that compare equal are one bit
law bool_eq:
  for a: Bool
  for b: Bool
  for e: {Bool.cmp(a, b) == EQ{} : Cmp}
  {a == b : Bool}

# the two bits that differ compare LT or GT
def bool_eq(a, b, e):
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      M.eq.bit.gone(&2, {False{} == True{} : Bool}, cmp.lt(e))
    case True{} False{}:
      M.eq.bit.gone(&2, {True{} == False{} : Bool}, cmp.gt(e))
    case True{} True{}:
      {==}

# LAW: a word comparison that ends EQ had tails that compared EQ
law fin_tail:
  for ab: Bool
  for bb: Bool
  for t: Cmp
  for e: {Word.cmp.fin(ab, bb, t) == EQ{} : Cmp}
  {t == EQ{} : Cmp}

# an answer of LT or GT from the tails is the answer, never EQ
def fin_tail(_ab, _bb, t, e):
  match t:
    case LT{}:
      M.eq.bit.gone(&2, {LT{} == EQ{} : Cmp}, cmp.lt(e))
    case EQ{}:
      {==}
    case GT{}:
      M.eq.bit.gone(&2, {GT{} == EQ{} : Cmp}, cmp.gt(e))

# LAW: and heads that compared EQ
law fin_head:
  for ab: Bool
  for bb: Bool
  for t: Cmp
  for e: {Word.cmp.fin(ab, bb, t) == EQ{} : Cmp}
  {Bool.cmp(ab, bb) == EQ{} : Cmp}

# and an EQ from the tails leaves the heads to answer
def fin_head(ab, bb, t, e):
  match t:
    case LT{}:
      M.eq.bit.gone(&2, {Bool.cmp(ab, bb) == EQ{} : Cmp}, cmp.lt(e))
    case EQ{}:
      e
    case GT{}:
      M.eq.bit.gone(&2, {Bool.cmp(ab, bb) == EQ{} : Cmp}, cmp.gt(e))

# LAW: two words that compare equal are one word
law word_eq:
  for +n: Nat
  for a: Word(n)
  for b: Word(n)
  for +e: {Word.cmp(n, a, b) == EQ{} : Cmp}
  {a == b : Word(n)}

# by induction on the width: the heads by the bit law, then the tails
def word_eq(n, a, b, e):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          Equal.trans(Word(1n+p), WCon{ab, at}, WCon{bb, at}, WCon{bb, bt},
            Equal.cong(Bool, Word(1n+p), x => WCon{x, at}, ab, bb,
              bool_eq(ab, bb, fin_head(ab, bb, Word.cmp(p, at, bt), e))),
            Equal.cong(Word(p), Word(1n+p), y => WCon{bb, y}, at, bt,
              word_eq(p, at, bt, fin_tail(ab, bb, Word.cmp(p, at, bt), e))))

# LAW: two code points that compare equal are one char
law u32_eq:
  for x: U32
  for y: U32
  for e: {U32.is_eq(x, y) == True{} : Bool}
  {Chr{x} == Chr{y} : Char}

# a code point is a word of thirty-two bits
def u32_eq(x, y, e):
  match x y:
    case U32{+wx} U32{+wy}:
      Equal.cong(Word(32n), Char, w => Chr{U32{w}}, wx, wy,
        word_eq(32n, wx, wy, cmp_is_eq(Word.cmp(32n, wx, wy), e)))

# LAW: two chars that compare equal are one char
law char_eq_true:
  for a: Char
  for b: Char
  for e: {Char.is_eq(a, b) == True{} : Bool}
  {a == b : Char}

# a char is a code point
def char_eq_true(a, b, e):
  match a b:
    case Chr{x} Chr{y}:
      u32_eq(x, y, e)


# LAW: a walk of two tails that ends True began with a True bit
law eq_go_head:
  for t1: String
  for t2: String
  for b: Bool
  for e: {String.eq.go(t1, t2, b) == True{} : Bool}
  {b == True{} : Bool}

# a False bit ends the walk at False
def eq_go_head(_t1, _t2, b, e):
  match b:
    case False{}:
      M.eq.bit.absurd(&2, {False{} == True{} : Bool}, e)
    case True{}:
      {==}

# LAW: two strings with a first char each, which read as equal, have one
# first char
law eq_head:
  for h1: Char
  for h2: Char
  for +t1: String
  for +t2: String
  for e: {String.eq(SCon{h1, t1}, SCon{h2, t2}) == True{} : Bool}
  {h1 == h2 : Char}

# the walk goes on to the tails from the heads' comparison, which must have
# been True for the walk to end True
def eq_head(h1, h2, t1, t2, e):
  match h1 h2:
    case Chr{+x} Chr{+y}:
      u32_eq(x, y, eq_go_head(t1, t2, Cmp.is_eq(U32.cmp(x, y)), e))

# LAW: and the rest of each reads as equal
law eq_tail:
  for h1: Char
  for h2: Char
  for +t1: String
  for +t2: String
  for +e: {String.eq(SCon{h1, t1}, SCon{h2, t2}) == True{} : Bool}
  {String.eq(t1, t2) == True{} : Bool}

# and the walk over the tails started from that True
def eq_tail(h1, h2, t1, t2, e):
  match h1 h2:
    case Chr{+x} Chr{+y}:
      Equal.trans(Bool, String.eq(t1, t2),
        String.eq.go(t1, t2, Cmp.is_eq(U32.cmp(x, y))), True{},
        Equal.cong(Bool, Bool, k => String.eq.go(t1, t2, k), True{},
          Cmp.is_eq(U32.cmp(x, y)),
          Equal.sym(Bool, Cmp.is_eq(U32.cmp(x, y)), True{},
            eq_go_head(t1, t2, Cmp.is_eq(U32.cmp(x, y)), e))),
        e)

# LAW: two strings that compare equal are one string
law string_eq_true:
  for a: String
  for b: String
  for +e: {String.eq(a, b) == True{} : Bool}
  {a == b : String}

# by induction on both strings: two of different lengths never read as
# equal, and two with a first char each have one head and equal tails
def string_eq_true(a, b, e):
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{h, t}:
      M.eq.bit.absurd(&2, {SNil{} == SCon{h, t} : String}, e)
    case SCon{Chr{x}, t} SNil{}:
      M.eq.bit.absurd(&2, {SCon{Chr{x}, t} == SNil{} : String}, e)
    case SCon{+h1, +t1} SCon{+h2, +t2}:
      Equal.trans(String, SCon{h1, t1}, SCon{h2, t1}, SCon{h2, t2},
        Equal.cong(Char, String, h => SCon{h, t1}, h1, h2,
          eq_head(h1, h2, t1, t2, e)),
        Equal.cong(String, String, t => SCon{h2, t}, t1, t2,
          string_eq_true(t1, t2, eq_tail(h1, h2, t1, t2, e))))

# LAW: two naturals that compare equal are one natural
law nat_eq_true:
  for a: Nat
  for b: Nat
  for +e: {Nat.is_eq(a, b) == True{} : Bool}
  {a == b : Nat}

# by induction on both: a zero and a successor never read as equal
def nat_eq_true(a, b, e):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      M.eq.bit.absurd(&2, {0n == 1n+q : Nat}, e)
    case 1n+p 0n:
      M.eq.bit.absurd(&2, {1n+p == 0n : Nat}, e)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, nat_eq_true(p, q, e))

# LAW: a natural compares equal to itself
law nat_eq_self:
  for n: Nat
  {Nat.is_eq(n, n) == True{} : Bool}

def nat_eq_self(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_eq_self(p)

# LAW: two code points that compare equal are one code point
law code_eq_true:
  for x: U32
  for y: U32
  for e: {U32.is_eq(x, y) == True{} : Bool}
  {x == y : U32}

def code_eq_true(x, y, e):
  match x y:
    case U32{+wx} U32{+wy}:
      Equal.cong(Word(32n), U32, w => U32{w}, wx, wy,
        word_eq(32n, wx, wy, cmp_is_eq(Word.cmp(32n, wx, wy), e)))
