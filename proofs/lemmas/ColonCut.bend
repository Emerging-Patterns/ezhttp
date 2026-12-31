# colon.cut finds what divide does at a colon (src/http.bend)
import Base
import ./LoopsAreWalks.bend as L
import ../../src/http.bend as Http

# a text starts with "" whatever it is
law started:
  for t: String
  for b: Bool
  {String.starts_with.go.if("", t, b) == b : Bool}

def started(t, b):
  match t b:
    case _ False{}:
      {==}
    case SNil{} True{}:
      {==}
    case SCon{_, _} True{}:
      {==}

# from a character on, once it is known whether it is the colon
law from:
  for t: String
  for +c: Char
  for hit: Bool
  {Http.colon.go(t, c, hit)
    == Http.divide.step(hit, c, t, 1n, _u => Http.divide.go(t, ":", 1n))
    : Http.Cut}

def from(t, c, hit):
  match t hit:
    case SNil{} True{}:
      {==}
    case SCon{_, _} True{}:
      {==}
    case SNil{} False{}:
      {==}
    case SCon{Chr{+d}, +u} False{}:
      %Equal.sym(Bool, String.starts_with.go.if("", u, U32.is_eq(d, 58)),
        U32.is_eq(d, 58), started(u, U32.is_eq(d, 58))) :
        {Http.divide.push(c, Http.colon.go(u, Chr{d}, U32.is_eq(d, 58)))
          == Http.divide.push(c, Http.divide.step(_, Chr{d}, u, 1n,
            _u => Http.divide.go(u, ":", 1n))) : Http.Cut}
      Equal.cong(Http.Cut, Http.Cut, x => Http.divide.push(c, x),
        Http.colon.go(u, Chr{d}, U32.is_eq(d, 58)),
        Http.divide.step(U32.is_eq(d, 58), Chr{d}, u, 1n,
          _u => Http.divide.go(u, ":", 1n)), from(u, Chr{d}, U32.is_eq(d, 58)))

# the whole of a text, as the walk cuts it
law cut.go:
  for s: String
  {Http.colon.cut(s) == Http.divide.go(s, ":", 1n) : Http.Cut}

def cut.go(s):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %Equal.sym(Bool, String.starts_with.go.if("", t, U32.is_eq(c, 58)),
        U32.is_eq(c, 58), started(t, U32.is_eq(c, 58))) :
        {Http.colon.go(t, Chr{c}, U32.is_eq(c, 58))
          == Http.divide.step(_, Chr{c}, t, 1n,
            _u => Http.divide.go(t, ":", 1n)) : Http.Cut}
      from(t, Chr{c}, U32.is_eq(c, 58))

# so the whole of a text is cut as divide cuts it
law cut:
  for +s: String
  {Http.colon.cut(s) == Http.divide(s, ":") : Http.Cut}

def cut(s):
  Equal.trans(Http.Cut, Http.colon.cut(s), Http.divide.go(s, ":", 1n),
    Http.divide(s, ":"), cut.go(s), L.walk(s, ":"))
