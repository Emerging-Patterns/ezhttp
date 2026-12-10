# a string against itself, for the cookie path rules: it starts with itself
# and equals itself
import Base
import ./BaseEqualities.bend as M1

law eq_self:
  for +s: String
  {String.eq(s, s) == True{} : Bool}

def eq_self(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %Equal.sym(Bool, Char.is_eq(h, h), True{}, M1.eq.char_eq_self(h))
        : {String.eq.go(t, t, _) == True{} : Bool}
      eq_self(t)

law starts_self:
  for +s: String
  {String.starts_with.go(s, s) == True{} : Bool}

def starts_self(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %Equal.sym(Bool, Char.is_eq(h, h), True{}, M1.eq.char_eq_self(h))
        : {String.starts_with.go.if(t, t, _) == True{} : Bool}
      starts_self(t)
