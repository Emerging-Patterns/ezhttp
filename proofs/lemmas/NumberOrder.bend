# the order of two U32 is the order of the numbers they write, and the order
# of natural numbers kept by sums and products
import Base
import ./BaseEqualities.bend as M

# --- a U32's order is its number's ---

law cmp_even:
  for a: Nat
  for b: Nat
  {Nat.cmp(Nat.double(a), Nat.double(b)) == Nat.cmp(a, b) : Cmp}

def cmp_even(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cmp_even(p, q)

law cmp_odd_even:
  for a: Nat
  for b: Nat
  {Nat.cmp(1n+Nat.double(a), Nat.double(b))
    == Word.cmp.fin(True{}, False{}, Nat.cmp(a, b)) : Cmp}

def cmp_odd_even(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cmp_odd_even(p, q)

law cmp_even_odd:
  for a: Nat
  for b: Nat
  {Nat.cmp(Nat.double(a), 1n+Nat.double(b))
    == Word.cmp.fin(False{}, True{}, Nat.cmp(a, b)) : Cmp}

def cmp_even_odd(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cmp_even_odd(p, q)

law fin_same:
  for b: Bool
  for c: Cmp
  {Word.cmp.fin(b, b, c) == c : Cmp}

def fin_same(b, c):
  match b c:
    case _ LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case True{} EQ{}:
      {==}
    case _ GT{}:
      {==}

law word_cmp:
  for +n: Nat
  for a: Word(n)
  for b: Word(n)
  {Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)) == Word.cmp(n, a, b) : Cmp}

def word_cmp(n, a, b):
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +x} WCon{False{}, +y}:
          Equal.trans(Cmp,
            Nat.cmp(Nat.double(Word.to_nat(p, x)), Nat.double(Word.to_nat(p, y))),
            Word.cmp(p, x, y),
            Word.cmp.fin(False{}, False{}, Word.cmp(p, x, y)),
            Equal.trans(Cmp,
              Nat.cmp(Nat.double(Word.to_nat(p, x)), Nat.double(Word.to_nat(p, y))),
              Nat.cmp(Word.to_nat(p, x), Word.to_nat(p, y)), Word.cmp(p, x, y),
              cmp_even(Word.to_nat(p, x), Word.to_nat(p, y)), word_cmp(p, x, y)),
            Equal.sym(Cmp, Word.cmp.fin(False{}, False{}, Word.cmp(p, x, y)),
              Word.cmp(p, x, y), fin_same(False{}, Word.cmp(p, x, y))))
        case WCon{True{}, +x} WCon{True{}, +y}:
          Equal.trans(Cmp,
            Nat.cmp(Nat.double(Word.to_nat(p, x)), Nat.double(Word.to_nat(p, y))),
            Word.cmp(p, x, y),
            Word.cmp.fin(True{}, True{}, Word.cmp(p, x, y)),
            Equal.trans(Cmp,
              Nat.cmp(Nat.double(Word.to_nat(p, x)), Nat.double(Word.to_nat(p, y))),
              Nat.cmp(Word.to_nat(p, x), Word.to_nat(p, y)), Word.cmp(p, x, y),
              cmp_even(Word.to_nat(p, x), Word.to_nat(p, y)), word_cmp(p, x, y)),
            Equal.sym(Cmp, Word.cmp.fin(True{}, True{}, Word.cmp(p, x, y)),
              Word.cmp(p, x, y), fin_same(True{}, Word.cmp(p, x, y))))
        case WCon{True{}, +x} WCon{False{}, +y}:
          Equal.trans(Cmp,
            Nat.cmp(1n+Nat.double(Word.to_nat(p, x)), Nat.double(Word.to_nat(p, y))),
            Word.cmp.fin(True{}, False{}, Nat.cmp(Word.to_nat(p, x), Word.to_nat(p, y))),
            Word.cmp.fin(True{}, False{}, Word.cmp(p, x, y)),
            cmp_odd_even(Word.to_nat(p, x), Word.to_nat(p, y)),
            Equal.cong(Cmp, Cmp, c => Word.cmp.fin(True{}, False{}, c),
              Nat.cmp(Word.to_nat(p, x), Word.to_nat(p, y)), Word.cmp(p, x, y),
              word_cmp(p, x, y)))
        case WCon{False{}, +x} WCon{True{}, +y}:
          Equal.trans(Cmp,
            Nat.cmp(Nat.double(Word.to_nat(p, x)), 1n+Nat.double(Word.to_nat(p, y))),
            Word.cmp.fin(False{}, True{}, Nat.cmp(Word.to_nat(p, x), Word.to_nat(p, y))),
            Word.cmp.fin(False{}, True{}, Word.cmp(p, x, y)),
            cmp_even_odd(Word.to_nat(p, x), Word.to_nat(p, y)),
            Equal.cong(Cmp, Cmp, c => Word.cmp.fin(False{}, True{}, c),
              Nat.cmp(Word.to_nat(p, x), Word.to_nat(p, y)), Word.cmp(p, x, y),
              word_cmp(p, x, y)))

law u32_cmp:
  for a: U32
  for b: U32
  {Nat.cmp(U32.to_nat(a), U32.to_nat(b)) == U32.cmp(a, b) : Cmp}

def u32_cmp(a, b):
  match a b:
    case U32{x} U32{y}:
      word_cmp(32n, x, y)

# --- at most ---

law ge_zero:
  for n: Nat
  {Nat.is_ge(n, 0n) == True{} : Bool}

def ge_zero(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

law not_ge_le.top:
  for n: Nat
  for b: Bool
  for e: {False{} == Nat.is_ge(n, 0n) : Bool}
  {b == True{} : Bool}

def not_ge_le.top(n, b, e):
  M.eq.bit.absurd(&2, {b == True{} : Bool},
    Equal.trans(Bool, False{}, Nat.is_ge(n, 0n), True{}, e, ge_zero(n)))

law not_ge_le:
  for a: Nat
  for b: Nat
  for e: {False{} == Nat.is_ge(a, 1n+b) : Bool}
  {Nat.is_le(a, b) == True{} : Bool}

def not_ge_le(a, b, e):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      not_ge_le.top(p, False{}, e)
    case 1n+p 1n+q:
      not_ge_le(p, q, e)

# a U32 that is not at least 16 is at most 15
law u32_nibble:
  for +a: U32
  for e: {False{} == U32.is_ge(a, 16) : Bool}
  {Nat.is_le(U32.to_nat(a), 15n) == True{} : Bool}

def u32_nibble(a, e):
  not_ge_le(U32.to_nat(a), 15n,
    Equal.trans(Bool, False{}, U32.is_ge(a, 16), Nat.is_ge(U32.to_nat(a), 16n),
      e, Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(a, 16),
        Nat.cmp(U32.to_nat(a), 16n),
        Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), 16n), U32.cmp(a, 16),
          u32_cmp(a, 16)))))

law le_zero:
  for n: Nat
  {Nat.is_le(0n, n) == True{} : Bool}

def le_zero(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

law le_self:
  for n: Nat
  {Nat.is_le(n, n) == True{} : Bool}

def le_self(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      le_self(p)

law le_trans:
  for a: Nat
  for b: Nat
  for c: Nat
  for ab: {Nat.is_le(a, b) == True{} : Bool}
  for bc: {Nat.is_le(b, c) == True{} : Bool}
  {Nat.is_le(a, c) == True{} : Bool}

def le_trans(a, b, c, ab, bc):
  match a b c:
    case 0n _ _:
      le_zero(c)
    case 1n+p 0n _:
      M.eq.bit.absurd(&2, {Nat.is_le(1n+p, c) == True{} : Bool}, ab)
    case 1n+p 1n+q 0n:
      M.eq.bit.absurd(&2, {False{} == True{} : Bool}, bc)
    case 1n+p 1n+q 1n+r:
      le_trans(p, q, r, ab, bc)

law le_step:
  for a: Nat
  for b: Nat
  for e: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(a, 1n+b) == True{} : Bool}

def le_step(a, b, e):
  match a b:
    case 0n _:
      le_zero(1n+b)
    case 1n+p 0n:
      M.eq.bit.absurd(&2, {Nat.is_le(1n+p, 1n) == True{} : Bool}, e)
    case 1n+p 1n+q:
      le_step(p, q, e)

law le_add_left:
  for n: Nat
  for +a: Nat
  for +b: Nat
  for e: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(a, Nat.add(n, b)) == True{} : Bool}

def le_add_left(n, a, b, e):
  match n:
    case 0n:
      e
    case 1n+m:
      +p = m
      le_step(a, Nat.add(p, b), le_add_left(p, a, b, e))

law le_add:
  for a: Nat
  for b: Nat
  for +c: Nat
  for +d: Nat
  for ab: {Nat.is_le(a, b) == True{} : Bool}
  for cd: {Nat.is_le(c, d) == True{} : Bool}
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}

def le_add(a, b, c, d, ab, cd):
  match a b:
    case 0n _:
      le_add_left(b, c, d, cd)
    case 1n+p 0n:
      M.eq.bit.absurd(&2, {Nat.is_le(1n+Nat.add(p, c), d) == True{} : Bool}, ab)
    case 1n+p 1n+q:
      le_add(p, q, c, d, ab, cd)

law le_mul:
  for +a: Nat
  for +b: Nat
  for +k: Nat
  for ab: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Nat.mul(a, k), Nat.mul(b, k)) == True{} : Bool}

def le_mul(a, b, k, ab):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      le_zero(Nat.add(k, Nat.mul(q, k)))
    case 1n+p 0n:
      M.eq.bit.absurd(&2, {Nat.is_le(Nat.mul(1n+p, k), 0n) == True{} : Bool}, ab)
    case 1n+p 1n+q:
      le_add(k, k, Nat.mul(p, k), Nat.mul(q, k), le_self(k), le_mul(p, q, k, ab))
