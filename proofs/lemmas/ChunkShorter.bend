# what follows a chunk is shorter than the body it was in, so the fuel of
# today's walks lasts
import Base
import ./BaseEqualities.bend as M1
import ./ChunkLineWhole.bend as Whole

law under:
  for x: Nat
  for y: Nat
  for g: Nat
  for e1: {Nat.is_le(x, y) == True{} : Bool}
  for e2: {Nat.is_lt(y, g) == True{} : Bool}
  {Nat.is_lt(x, g) == True{} : Bool}

def under(x, y, g, e1, e2):
  match x y g:
    case 0n 0n 0n:
      e2
    case 0n 1n+_q 0n:
      e2
    case 0n _ 1n+_h:
      {==}
    case 1n+_p 0n _:
      M1.eq.bit.absurd(&2, {Nat.is_lt(1n+_p, g) == True{} : Bool}, e1)
    case 1n+p 1n+_q 0n:
      e2
    case 1n+p 1n+q 1n+h:
      under(p, q, h, e1, e2)

law weaken:
  for a: Nat
  for g: Nat
  for e: {Nat.is_lt(a, g) == True{} : Bool}
  {Nat.is_lt(a, 1n+g) == True{} : Bool}

def weaken(a, g, e):
  match a g:
    case 0n _:
      {==}
    case 1n+p 0n:
      M1.eq.bit.absurd(&2, {Nat.is_lt(1n+p, 1n) == True{} : Bool}, e)
    case 1n+p 1n+h:
      weaken(p, h, e)

law gap:
  for k: Nat
  for +x: Nat
  for +y: Nat
  for +g: Nat
  for +e1: {Nat.is_le(x, y) == True{} : Bool}
  for e2: {Nat.is_lt(Nat.add(k, 2n+y), 2n+g) == True{} : Bool}
  {Nat.is_lt(x, g) == True{} : Bool}

def gap(k, x, y, g, e1, e2):
  match k:
    case 0n:
      under(x, y, g, e1, e2)
    case 1n+ +j:
      gap(j, x, y, g, e1, weaken(Nat.add(j, 2n+y), 1n+g, e2))

law length.lf:
  for b: String
  for +a: String
  {String.length(Whole.lf(b, a))
    == Nat.add(String.length(b), 2n+String.length(a)) : Nat}

def length.lf(b, a):
  match b:
    case SNil{}:
      {==}
    case SCon{_h, t}:
      Equal.cong(Nat, Nat, x => 1n+x, String.length(Whole.lf(t, a)),
        Nat.add(String.length(t), 2n+String.length(a)), length.lf(t, a))

law le.self:
  for n: Nat
  {Nat.is_le(n, n) == True{} : Bool}

def le.self(n):
  match n:
    case 0n:
      {==}
    case 1n+m:
      le.self(m)

law le.up:
  for x: Nat
  for y: Nat
  for e: {Nat.is_le(x, y) == True{} : Bool}
  {Nat.is_le(x, 1n+y) == True{} : Bool}

def le.up(x, y, e):
  match x y:
    case 0n _:
      {==}
    case 1n+p 0n:
      M1.eq.bit.absurd(&2, {Nat.is_le(p, 0n) == True{} : Bool}, e)
    case 1n+p 1n+q:
      le.up(p, q, e)

# what is left of a text after some characters is no longer than the text
law drop.le:
  for a: String
  for n: Nat
  {Nat.is_le(String.length(String.drop(a, n)), String.length(a)) == True{}
    : Bool}

def drop.le(a, n):
  match a n:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+_m:
      {==}
    case SCon{_c, +t} 0n:
      le.self(1n+String.length(t))
    case SCon{_c, +t} 1n+ +m:
      le.up(String.length(String.drop(t, m)), String.length(t), drop.le(t, m))

# LAW: what follows a line, its CR LF and n characters fits the fuel left
law next:
  for +b: String
  for +a: String
  for +n: Nat
  for +g: Nat
  for e: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  {Nat.is_lt(String.length(String.drop(a, n)), g) == True{} : Bool}

def next(b, a, n, g, e):
  gap(String.length(b), String.length(String.drop(a, n)), String.length(a), g,
    drop.le(a, n),
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(String.length(b), 2n+String.length(a)), 2n+g),
      Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g), True{},
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, 2n+g),
        Nat.add(String.length(b), 2n+String.length(a)),
        String.length(Whole.lf(b, a)),
        Equal.sym(Nat, String.length(Whole.lf(b, a)),
          Nat.add(String.length(b), 2n+String.length(a)), length.lf(b, a))),
      e))
