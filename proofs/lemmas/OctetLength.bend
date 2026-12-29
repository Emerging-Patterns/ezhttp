# a text's count of octets is its length
import Base
import ../../src/http.bend as Http
import ../../laws/OneOctetPerChar.bend as L1
import ./NatOrder.bend as M1

# the count so far and the length of the rest
law len_go:
  for s: String
  for +so_far: Nat
  {Http.octs.len.go(s, so_far) == Nat.add(so_far, String.length(s)) : Nat}

def len_go(s, so_far):
  match s:
    case SNil{}:
      Equal.sym(Nat, Nat.add(so_far, 0n), so_far, M1.add_zero(so_far))
    case SCon{h, +t}:
      Equal.trans(Nat, Http.octs.len.go(t, 1n+so_far),
        1n+Nat.add(so_far, String.length(t)),
        Nat.add(so_far, 1n+String.length(t)),
        len_go(t, 1n+so_far),
        Equal.sym(Nat, Nat.add(so_far, 1n+String.length(t)),
          1n+Nat.add(so_far, String.length(t)),
          M1.add_succ(so_far, String.length(t))))

def L1.octs_len(s):
  len_go(s, 0n)

# one character more is one octet more
law len_cons:
  for +h: Char
  for +t: String
  {1n+Http.octs.len(t) == Http.octs.len(SCon{h, t}) : Nat}

def len_cons(h, t):
  Equal.trans(Nat, 1n+Http.octs.len(t), 1n+String.length(t),
    Http.octs.len(SCon{h, t}),
    Equal.cong(Nat, Nat, x => 1n+x, Http.octs.len(t), String.length(t),
      L1.octs_len(t)),
    Equal.sym(Nat, Http.octs.len(SCon{h, t}), 1n+String.length(t),
      L1.octs_len(SCon{h, t})))
