# a text's octets written with those so far kept last first (wire.payload.go)
# are wire.payload.text's, and utf8.len counts them
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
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

# --- a plain text is its own octets ---

# a text found plain was plain so far
law plain_so_far:
  for s: String
  for so_far: Bool
  for _e: {Spec.wire.plain(s, so_far) == True{} : Bool}
  {so_far == True{} : Bool}

def plain_so_far(s, so_far, e):
  match s so_far:
    case SNil{} False{}:
      e
    case SCon{Chr{_cp}, _t} False{}:
      e
    case _ True{}:
      {==}

# a character below U+0080 is sent as it is
law plain_char:
  for +cp: U32
  for +rest: String
  for plain: Bool
  for e: {plain == True{} : Bool}
  {Body.octets.chars(Pct.utf8.one(cp, plain)) ++ rest
    == SCon{Chr{cp}, rest} : String}

def plain_char(cp, rest, plain, e):
  %Equal.sym(Bool, plain, True{}, e)
    : {Body.octets.chars(Pct.utf8.one(cp, _)) ++ rest
      == SCon{Chr{cp}, rest} : String}
  {==}

# the rest of a plain text is plain
law plain_rest:
  for +t: String
  for so_far: Bool
  for low: {so_far == True{} : Bool}
  for e: {Spec.wire.plain(t, so_far) == True{} : Bool}
  {Spec.wire.plain(t, True{}) == True{} : Bool}

def plain_rest(t, so_far, low, e):
  %low : {Spec.wire.plain(t, _) == True{} : Bool}
  e

law plain_text:
  for s: String
  for +e: {Spec.wire.plain(s, True{}) == True{} : Bool}
  {Spec.wire.payload.text(s, "") == s : String}

def plain_text(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+cp}, +t}:
      +low = plain_so_far(t, U32.is_lt(cp, 128), e)
      +rest = plain_rest(t, U32.is_lt(cp, 128), low, e)
      Equal.trans(String,
        Spec.wire.payload.text(SCon{Chr{cp}, t}, ""),
        SCon{Chr{cp}, Spec.wire.payload.text(t, "")},
        SCon{Chr{cp}, t},
        plain_char(cp, Spec.wire.payload.text(t, ""), U32.is_lt(cp, 128), low),
        Equal.cong(String, String, x => SCon{Chr{cp}, x},
          Spec.wire.payload.text(t, ""), t, plain_text(t, rest)))

# what is sent, whether the text is plain or not
law sent_of:
  for +s: String
  for plain: Bool
  for e: {Spec.wire.plain(s, True{}) == plain : Bool}
  {Spec.wire.payload.of(s, plain) == Spec.wire.payload.text(s, "") : String}

def sent_of(s, plain, e):
  match plain:
    case True{}:
      Equal.sym(String, Spec.wire.payload.text(s, ""), s, plain_text(s, e))
    case False{}:
      sent_go(s, "")

# --- a text packed for sending ---

# the one walk answers the count of a plain text, and nothing for another
law sized_plain:
  for +s: String
  for +n: U32
  for +so_far: Bool
  {Spec.wire.sized(s, n, so_far)
    == Bool.pick(Maybe<&2, U32>, Spec.wire.plain(s, so_far),
      Some{Bytes.count(s, n)}, None{}) : Maybe<&2, U32>}

def sized_plain(s, n, so_far):
  match s so_far:
    case SNil{} False{}:
      {==}
    case SCon{Chr{_cp}, _t} False{}:
      {==}
    case SNil{} True{}:
      {==}
    case SCon{Chr{+cp}, +t} True{}:
      sized_plain(t, U32.add(n, 1), U32.is_lt(cp, 128))

# a text packed with the count it was walked for holds its payload's octets
law packed_of:
  for +s: String
  for plain: Bool
  {Spec.wire.octets.of(s,
      Bool.pick(Maybe<&2, U32>, plain, Some{Bytes.count(s, 0)}, None{}))
    == Bytes.from_string(Spec.wire.payload.of(s, plain)) : Bytes.Bytes}

def packed_of(s, plain):
  match plain:
    case True{}:
      {==}
    case False{}:
      {==}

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
