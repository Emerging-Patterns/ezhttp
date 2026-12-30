# a text's octets written with those so far kept last first (wire.payload.go)
# are wire.payload.text's, and utf8.len counts them
import Base
import ../../src/body.bend as Body
import ../../src/http.bend as Http
import ../../src/pct.bend as Pct
import ../../src/wirespec.bend as Spec
import ./NatOrder.bend as Order
import ./TrimmedBlanks.bend as Turn
import ./WalksOverAppendedText.bend as W

# a character put in front of the octets so far is its UTF-8 put there
law put_utf8:
  for +cp: U32
  for so_far: String
  for plain: Bool
  {Spec.wire.payload.put(cp, so_far, plain)
    == String.reverse.go(Body.octets.chars(Pct.utf8.one(cp, plain)), so_far)
    : String}

def put_utf8(cp, so_far, plain):
  match plain:
    case True{}:
      {==}
    case False{}:
      {==}

law sent_go:
  for s: String
  for +so_far: String
  {Spec.wire.payload.go(s, so_far)
    == String.reverse.go(so_far, Spec.wire.payload.text(s, "")) : String}

def sent_go(s, so_far):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+cp}, +t}:
      +one = Body.octets.chars(Pct.utf8(cp))
      +rest = Spec.wire.payload.text(t, "")
      %Equal.sym(String, Spec.wire.payload.put(cp, so_far, U32.is_lt(cp, 128)),
        String.reverse.go(one, so_far),
        put_utf8(cp, so_far, U32.is_lt(cp, 128)))
        : {Spec.wire.payload.go(t, _)
          == String.reverse.go(so_far, one ++ rest) : String}
      Equal.trans(String,
        Spec.wire.payload.go(t, String.reverse.go(one, so_far)),
        String.reverse.go(String.reverse.go(one, so_far), rest),
        String.reverse.go(so_far, one ++ rest),
        sent_go(t, String.reverse.go(one, so_far)),
        Turn.go_go(one, so_far, rest))

# --- a character's width is how many octets it is sent as ---

law three:
  for +cp: U32
  for b: Bool
  {Bool.pick(Nat, b, 3n, 4n)
    == String.length(Body.octets.chars(Pct.utf8.three(cp, b))) : Nat}

def three(cp, b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law two:
  for +cp: U32
  for b: Bool
  {Bool.pick(Nat, b, 2n, Bool.pick(Nat, U32.is_lt(cp, 65536), 3n, 4n))
    == String.length(Body.octets.chars(Pct.utf8.two(cp, b))) : Nat}

def two(cp, b):
  match b:
    case True{}:
      {==}
    case False{}:
      three(cp, U32.is_lt(cp, 65536))

law one:
  for +cp: U32
  for b: Bool
  {Bool.pick(Nat, b, 1n, Bool.pick(Nat, U32.is_lt(cp, 2048), 2n,
    Bool.pick(Nat, U32.is_lt(cp, 65536), 3n, 4n)))
    == String.length(Body.octets.chars(Pct.utf8.one(cp, b))) : Nat}

def one(cp, b):
  match b:
    case True{}:
      {==}
    case False{}:
      two(cp, U32.is_lt(cp, 2048))

law len_go:
  for s: String
  for +so_far: Nat
  {Http.utf8.len.go(s, so_far)
    == Nat.add(so_far, String.length(Spec.wire.payload.text(s, ""))) : Nat}

def len_go(s, so_far):
  match s:
    case SNil{}:
      Equal.sym(Nat, Nat.add(so_far, 0n), so_far, Order.add_zero(so_far))
    case SCon{Chr{+cp}, +t}:
      +w = Http.utf8.width(cp)
      +chars = Body.octets.chars(Pct.utf8(cp))
      +rest = Spec.wire.payload.text(t, "")
      %Equal.sym(Nat, String.length(chars ++ rest),
        Nat.add(String.length(chars), String.length(rest)),
        W.len_app(chars, rest))
        : {Http.utf8.len.go(t, Nat.add(so_far, w)) == Nat.add(so_far, _) : Nat}
      %one(cp, U32.is_lt(cp, 128))
        : {Http.utf8.len.go(t, Nat.add(so_far, w))
          == Nat.add(so_far, Nat.add(_, String.length(rest))) : Nat}
      Equal.trans(Nat, Http.utf8.len.go(t, Nat.add(so_far, w)),
        Nat.add(Nat.add(so_far, w), String.length(rest)),
        Nat.add(so_far, Nat.add(w, String.length(rest))),
        len_go(t, Nat.add(so_far, w)),
        W.add_assoc(so_far, w, String.length(rest)))
