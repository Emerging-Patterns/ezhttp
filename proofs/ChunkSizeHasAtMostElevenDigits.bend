# proofs of laws/ChunkSizeHasAtMostElevenDigits.bend
import Base
import ../src/http.bend as Http
import ../laws/ChunkSizeHasAtMostElevenDigits.bend as Laws
import ../laws/defs/HexDigits.bend as Hex
import ./lemmas/BaseEqualities.bend as M
import ./lemmas/EqualMeansOne.bend as One
import ./lemmas/NumberOrder.bend as Ord

def Laws.size_accepted(_token):
  {==}

# --- the number k more digits make is at most the one k digits F make ---

law tops_mono:
  for k: Nat
  for +a: Nat
  for +b: Nat
  for e: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Hex.tops(k, a), Hex.tops(k, b)) == True{} : Bool}

def tops_mono(k, a, b, e):
  match k:
    case 0n:
      e
    case 1n+p:
      tops_mono(p, Nat.add(Nat.mul(a, 16n), 15n), Nat.add(Nat.mul(b, 16n), 15n),
        Ord.le_add(Nat.mul(a, 16n), Nat.mul(b, 16n), 15n, 15n,
          Ord.le_mul(a, b, 16n, e), {==}))

law grows:
  for a: Nat
  {Nat.is_le(a, Nat.add(Nat.mul(a, 16n), 15n)) == True{} : Bool}

def grows(a):
  match a:
    case 0n:
      {==}
    case 1n+q:
      +p = q
      Ord.le_add_left(15n, p, Nat.add(Nat.mul(p, 16n), 15n), grows(p))

law tops_from:
  for k: Nat
  for +a: Nat
  {Nat.is_le(a, Hex.tops(k, a)) == True{} : Bool}

def tops_from(k, a):
  match k:
    case 0n:
      Ord.le_self(a)
    case 1n+q:
      +p = q
      +b = Nat.add(Nat.mul(a, 16n), 15n)
      Ord.le_trans(a, b, Hex.tops(p, b), grows(a), tops_from(p, b))

# --- the size read is at most that ---

law go_tops.arm:
  for +h: Char
  for +t: String
  for +p: Nat
  for +acc: Nat
  for stop: Bool
  for es: {stop == U32.is_ge(Http.hex.val(h), 16) : Bool}
  for ih: @a: Nat -> {Nat.is_le(Http.hex.go(t, a), Hex.tops(p, a)) == True{}
    : Bool}
  {Nat.is_le(Http.hex.step(stop, acc, _u => Http.hex.go(t,
    Nat.add(Nat.mul(acc, 16n), U32.to_nat(Http.hex.val(h))))),
    Hex.tops(1n+p, acc)) == True{} : Bool}

def go_tops.arm(h, t, p, acc, stop, es, ih):
  match stop:
    case True{}:
      tops_from(1n+p, acc)
    case False{}:
      +v = Nat.add(Nat.mul(acc, 16n), U32.to_nat(Http.hex.val(h)))
      +top = Nat.add(Nat.mul(acc, 16n), 15n)
      Ord.le_trans(Http.hex.go(t, v), Hex.tops(p, v), Hex.tops(p, top), ih(v),
        tops_mono(p, v, top,
          Ord.le_add(Nat.mul(acc, 16n), Nat.mul(acc, 16n),
            U32.to_nat(Http.hex.val(h)), 15n, Ord.le_self(Nat.mul(acc, 16n)),
            Ord.u32_nibble(Http.hex.val(h), es))))

law go_tops:
  for s: String
  for k: Nat
  for +acc: Nat
  for e: {Nat.is_le(String.length(s), k) == True{} : Bool}
  {Nat.is_le(Http.hex.go(s, acc), Hex.tops(k, acc)) == True{} : Bool}

def go_tops(s, k, acc, e):
  match s k:
    case SNil{} _:
      tops_from(k, acc)
    case SCon{h, t} 0n:
      M.eq.bit.absurd(&2, {Nat.is_le(Http.hex.go(SCon{h, t}, acc), acc)
        == True{} : Bool}, e)
    case SCon{+h, +t} 1n+q:
      +p = q
      go_tops.arm(h, t, p, acc, U32.is_ge(Http.hex.val(h), 16), {==},
        a => go_tops(t, p, a, e))

# --- leading zeros ---

law bare_go.arm:
  for +h: Char
  for +t: String
  for zero: Bool
  for e: {zero == Char.is_eq(h, '0') : Bool}
  for ih: {Http.hex.go(t, 0n) == Http.hex.go(Http.zeros.bare(t), 0n) : Nat}
  {Http.hex.go(SCon{h, t}, 0n)
    == Http.hex.go(Http.zeros.bare.at(zero, h, t, _u => Http.zeros.bare(t)), 0n)
    : Nat}

def bare_go.arm(h, t, zero, e, ih):
  match zero:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Nat, Http.hex.go(SCon{h, t}, 0n),
        Http.hex.go(SCon{'0', t}, 0n), Http.hex.go(Http.zeros.bare(t), 0n),
        Equal.cong(Char, Nat, c => Http.hex.go(SCon{c, t}, 0n), h, '0',
          One.char_eq_true(h, '0', Equal.sym(Bool, True{}, Char.is_eq(h, '0'),
            e))),
        ih)

law bare_go:
  for s: String
  {Http.hex.go(s, 0n) == Http.hex.go(Http.zeros.bare(s), 0n) : Nat}

def bare_go(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      bare_go.arm(h, t, Char.is_eq(h, '0'), {==}, bare_go(t))

def Laws.size_zeros(_token):
  {==}

def Laws.size_zeros_bare(_token):
  {==}

def Laws.size_bounded(before, k, e):
  +kk = k
  +token = Http.chunks.token(before)
  Equal.trans(Bool, Nat.is_le(Http.hex.go(token, 0n), Hex.tops(kk, 0n)),
    Nat.is_le(Http.hex.go(Http.zeros.bare(token), 0n), Hex.tops(kk, 0n)), True{},
    Equal.cong(Nat, Bool, n => Nat.is_le(n, Hex.tops(kk, 0n)),
      Http.hex.go(token, 0n), Http.hex.go(Http.zeros.bare(token), 0n),
      bare_go(token)),
    go_tops(Http.zeros.bare(token), kk, 0n,
      Equal.sym(Bool, True{}, Nat.is_le(String.length(Http.zeros.bare(token)), kk),
        e)))
