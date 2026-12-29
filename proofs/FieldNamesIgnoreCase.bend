# proofs of laws/FieldNamesIgnoreCase.bend
import Base
import ../src/http.bend as Http
import ../src/safe.bend as Safe
import ../laws/FieldNamesIgnoreCase.bend as Laws

# a step of one walk is a step of the other
law same_step:
  for same: Bool
  for +a: Bool
  for +pt: String
  for +t: String
  for e: {a == String.starts_with.go(pt, t) : Bool}
  {Safe.all.step(same, _u => a) == String.starts_with.go.if(pt, t, same) : Bool}

def same_step(same, a, pt, t, e):
  match same:
    case True{}:
      e
    case False{}:
      {==}

# lower case as far as the prefix goes is lower case all the way
law opens_is:
  for p: String
  for s: String
  {Http.head.opens(p, s) == String.starts_with.go(p, String.to_lower(s)) : Bool}

def opens_is(p, s):
  match p s:
    case SNil{} _:
      {==}
    case SCon{y, yt} SNil{}:
      {==}
    case SCon{+y, +yt} SCon{+x, +xt}:
      same_step(Char.is_eq(Char.to_lower(x), y), Http.head.opens(yt, xt), yt,
        String.to_lower(xt), opens_is(yt, xt))

def Laws.head_hit_ignores_case(h, name):
  opens_is(name ++ ":", h)
