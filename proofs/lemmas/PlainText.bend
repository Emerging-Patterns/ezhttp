# received octets that are all ASCII are their own text (src/qs.bend
# octets.text)
import Base
import ../../src/qs.bend as Qs
import ./BaseEqualities.bend as M1

# whether every character is an octet of ASCII
def plain(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(U32.is_lt(c, 128), plain(t))

# --- ASCII octets are their own text ---

# one that is ASCII is a character between characters
law plain_step:
  for +c: U32
  for +t: String
  for +so_far: String
  for low: Bool
  for +e: {low == U32.is_lt(c, 128) : Bool}
  for h: {low == True{} : Bool}
  {Qs.octets.text.go(t, Qs.Idle{}, SCon{Chr{c}, so_far})
    == Qs.octets.text.go(SCon{Chr{c}, t}, Qs.Idle{}, so_far) : String}

def plain_step(c, t, so_far, low, e, h):
  match low:
    case False{}:
      M1.eq.bit.absurd(&2, {Qs.octets.text.go(t, Qs.Idle{},
        SCon{Chr{c}, so_far})
        == Qs.octets.text.go(SCon{Chr{c}, t}, Qs.Idle{}, so_far) : String}, h)
    case True{}:
      %e : {Qs.octets.text.go(t, Qs.Idle{}, SCon{Chr{c}, so_far})
        == Qs.text.lead(c, so_far, st => s => Qs.octets.text.go(t, st, s),
          Qs.lead.ascii(c, _)) : String}
      {==}

# so the text of ASCII octets is the octets, after the text so far
law go:
  for s: String
  for +so_far: String
  for +h: {plain(s) == True{} : Bool}
  {Qs.octets.text.go(s, Qs.Idle{}, so_far) == String.reverse.go(so_far, s)
    : String}

def go(s, so_far, h):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %plain_step(c, t, so_far, U32.is_lt(c, 128), {==},
        M1.eq.and.left(U32.is_lt(c, 128), plain(t), h)) :
        {_ == String.reverse.go(SCon{Chr{c}, so_far}, t) : String}
      go(t, SCon{Chr{c}, so_far},
        M1.eq.and.right(U32.is_lt(c, 128), plain(t), h))
