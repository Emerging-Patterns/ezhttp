# which octets of a size line are blanks, `;`, `0` and hex digits: none is two
# of blank, `;` and digit
import Base
import ../../src/http.bend as Http
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./NumberOrder.bend as Num
import ./EqualMeansOne.bend as One

law hex_same:
  for x: U32
  {Line.scan.hex.of(x) == Http.hex.of(x) : U32}

def hex_same(_x):
  {==}

# a number at most m is under any k over m
law under:
  for a: Nat
  for m: Nat
  for k: Nat
  for e1: {Nat.is_le(a, m) == True{} : Bool}
  for e2: {Nat.is_lt(m, k) == True{} : Bool}
  {Nat.is_ge(a, k) == False{} : Bool}

def under(a, m, k, e1, e2):
  match a m k:
    case _ 0n 0n:
      M1.eq.bit.absurd(&2, {Nat.is_ge(a, 0n) == False{} : Bool}, e2)
    case _ 1n+q 0n:
      M1.eq.bit.absurd(&2, {Nat.is_ge(a, 0n) == False{} : Bool}, e2)
    case 0n _ 1n+r:
      {==}
    case 1n+p 0n 1n+r:
      M1.eq.bit.absurd(&2, {Nat.is_ge(1n+p, 1n+r) == False{} : Bool}, e1)
    case 1n+p 1n+q 1n+r:
      under(p, q, r, e1, e2)

law le_nat:
  for +x: U32
  for +y: U32
  for e: {U32.is_le(x, y) == True{} : Bool}
  {Nat.is_le(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool}

def le_nat(x, y, e):
  Equal.trans(Bool, Nat.is_le(U32.to_nat(x), U32.to_nat(y)), U32.is_le(x, y),
    True{}, Equal.cong(Cmp, Bool, c => Cmp.is_le(c),
      Nat.cmp(U32.to_nat(x), U32.to_nat(y)), U32.cmp(x, y), Num.u32_cmp(x, y)),
    e)

law low:
  for +x: U32
  for +k: U32
  for e: {U32.is_le(x, 13) == True{} : Bool}
  for ek: {Nat.is_lt(13n, U32.to_nat(k)) == True{} : Bool}
  {U32.is_ge(x, k) == False{} : Bool}

def low(x, k, e, ek):
  Equal.trans(Bool, U32.is_ge(x, k), Nat.is_ge(U32.to_nat(x), U32.to_nat(k)),
    False{}, Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(x, k),
      Nat.cmp(U32.to_nat(x), U32.to_nat(k)),
      Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(k)), U32.cmp(x, k),
        Num.u32_cmp(x, k))),
    under(U32.to_nat(x), 13n, U32.to_nat(k), le_nat(x, 13, e), ek))

law low_hex:
  for +x: U32
  for +e: {U32.is_le(x, 13) == True{} : Bool}
  {U32.is_lt(Http.hex.of(x), 16) == False{} : Bool}

def low_hex(x, e):
  %Equal.sym(Bool, U32.is_ge(x, 48), False{}, low(x, 48, e, {==}))
    : {U32.is_lt(Bool.pick(U32, Bool.and(_, U32.is_le(x, 57)), U32.sub(x, 48),
      Bool.pick(U32, Bool.and(U32.is_ge(x, 97), U32.is_le(x, 102)),
        U32.sub(x, 87), Bool.pick(U32, Bool.and(U32.is_ge(x, 65),
          U32.is_le(x, 70)), U32.sub(x, 55), 16))), 16) == False{} : Bool}
  %Equal.sym(Bool, U32.is_ge(x, 97), False{}, low(x, 97, e, {==}))
    : {U32.is_lt(Bool.pick(U32, Bool.and(_, U32.is_le(x, 102)),
      U32.sub(x, 87), Bool.pick(U32, Bool.and(U32.is_ge(x, 65),
        U32.is_le(x, 70)), U32.sub(x, 55), 16)), 16) == False{} : Bool}
  %Equal.sym(Bool, U32.is_ge(x, 65), False{}, low(x, 65, e, {==}))
    : {U32.is_lt(Bool.pick(U32, Bool.and(_, U32.is_le(x, 70)),
      U32.sub(x, 55), 16), 16) == False{} : Bool}
  {==}

law blank_hex.of:
  for +x: U32
  for space: Bool
  for +es: {space == U32.is_eq(x, 32) : Bool}
  for +e: {Bool.or(space, Bool.and(U32.is_ge(x, 9), U32.is_le(x, 13)))
    == True{} : Bool}
  {U32.is_lt(Http.hex.of(x), 16) == False{} : Bool}

def blank_hex.of(x, space, es, e):
  match space:
    case True{}:
      %Equal.sym(U32, x, 32, One.code_eq_true(x, 32,
        Equal.sym(Bool, True{}, U32.is_eq(x, 32), es)))
        : {U32.is_lt(Http.hex.of(_), 16) == False{} : Bool}
      {==}
    case False{}:
      low_hex(x, M1.eq.and.right(U32.is_ge(x, 9), U32.is_le(x, 13), e))

# LAW: a blank is no hex digit
law blank_hex:
  for c: Char
  for +e: {Char.is_space(c) == True{} : Bool}
  {Http.hex.digit(c) == False{} : Bool}

def blank_hex(c, e):
  match c:
    case Chr{+x}:
      blank_hex.of(x, U32.is_eq(x, 32), {==}, e)

# LAW: nor is `;`, which is no blank either
law semi_blank:
  for +c: Char
  for e: {Char.is_eq(c, ';') == True{} : Bool}
  {Char.is_space(c) == False{} : Bool}

def semi_blank(c, e):
  %Equal.sym(Char, c, ';', One.char_eq_true(c, ';', e))
    : {Char.is_space(_) == False{} : Bool}
  {==}

law semi_hex:
  for +c: Char
  for e: {Char.is_eq(c, ';') == True{} : Bool}
  {Http.hex.digit(c) == False{} : Bool}

def semi_hex(c, e):
  %Equal.sym(Char, c, ';', One.char_eq_true(c, ';', e))
    : {Http.hex.digit(_) == False{} : Bool}
  {==}

# LAW: a `0` is a hex digit worth nothing, and no blank or `;`
law zero_val:
  for +c: Char
  for e: {Char.is_eq(c, '0') == True{} : Bool}
  {Http.hex.val(c) == 0 : U32}

def zero_val(c, e):
  %Equal.sym(Char, c, '0', One.char_eq_true(c, '0', e))
    : {Http.hex.val(_) == 0 : U32}
  {==}

law zero_hex:
  for +c: Char
  for e: {Char.is_eq(c, '0') == True{} : Bool}
  {Http.hex.digit(c) == True{} : Bool}

def zero_hex(c, e):
  %Equal.sym(Char, c, '0', One.char_eq_true(c, '0', e))
    : {Http.hex.digit(_) == True{} : Bool}
  {==}
