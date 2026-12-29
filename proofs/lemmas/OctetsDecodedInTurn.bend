# octets decoded with the text so far kept last first (octets.text.go) are
# what utf.dec decodes, after that text
import Base
import ../../src/qs.bend as Qs

# a byte between characters
law lead_go:
  for +b: U32
  for +so_far: String
  for +t: String
  for l: Qs.Lead
  for ih: @st: Qs.Utf -> @s: String -> {Qs.octets.text.go(t, st, s)
    == String.reverse.go(s, Qs.utf.dec(Qs.octets.toks(t), st)) : String}
  {Qs.text.lead(b, so_far, st => s => Qs.octets.text.go(t, st, s), l)
    == String.reverse.go(so_far,
      Qs.utf.lead(b, st => Qs.utf.dec(Qs.octets.toks(t), st), l)) : String}

def lead_go(b, so_far, t, l, ih):
  match l:
    case Qs.Ascii{}:
      ih(Qs.Idle{})(SCon{Chr{b}, so_far})
    case Qs.Bad{}:
      ih(Qs.Idle{})(SCon{Qs.fffd(), so_far})
    case Qs.Opens{cp, left, lo, hi}:
      ih(Qs.Need{cp, left, lo, hi})(so_far)

# a byte inside a sequence
law byte_go:
  for +cp: U32
  for left: Nat
  for +b: U32
  for +so_far: String
  for +t: String
  for fits: Bool
  for ih: @st: Qs.Utf -> @s: String -> {Qs.octets.text.go(t, st, s)
    == String.reverse.go(s, Qs.utf.dec(Qs.octets.toks(t), st)) : String}
  {Qs.text.byte(cp, left, b, so_far, st => s => Qs.octets.text.go(t, st, s),
    fits)
    == String.reverse.go(so_far, Qs.utf.byte(cp, left, b,
      st => Qs.utf.dec(Qs.octets.toks(t), st), fits)) : String}

def byte_go(cp, left, b, so_far, t, fits, ih):
  match left fits:
    case 0n True{}:
      ih(Qs.Idle{})(SCon{Chr{Qs.utf.add(cp, b)}, so_far})
    case 1n+l True{}:
      ih(Qs.Need{Qs.utf.add(cp, b), l, 128, 191})(so_far)
    case _ False{}:
      lead_go(b, SCon{Qs.fffd(), so_far}, t, Qs.lead(b), ih)

law text_go:
  for o: String
  for st: Qs.Utf
  for +so_far: String
  {Qs.octets.text.go(o, st, so_far)
    == String.reverse.go(so_far, Qs.utf.dec(Qs.octets.toks(o), st)) : String}

def text_go(o, st, so_far):
  match o st:
    case SNil{} _:
      {==}
    case SCon{c, +t} Qs.Idle{}:
      +b = Char.to_u32(c)
      lead_go(b, so_far, t, Qs.lead(b), st2 => s2 => text_go(t, st2, s2))
    case SCon{c, +t} Qs.Need{+cp, left, +lo, +hi}:
      +b = Char.to_u32(c)
      byte_go(cp, left, b, so_far, t,
        Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)),
        st2 => s2 => text_go(t, st2, s2))
