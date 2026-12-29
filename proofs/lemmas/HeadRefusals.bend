# facts about why a head is refused: one reason among several is enough
import Base
import ../../src/http.bend as Http
import ../../laws/defs/HeadRefused.bend as R
import ./BaseEqualities.bend as M1

# a reason that is there whatever comes before it
def refused_or(
  m: Maybe<&2, String>,
  +rest: Maybe<&2, String>,
  e: {R.refused(rest) == True{} : Bool}
) -> {R.refused(Http.fault.or(m, _u => rest)) == True{} : Bool}:
  match m:
    case Some{why}:
      {==}
    case None{}:
      e

# a reason that is there whatever comes after it
def refused_here(
  m: Maybe<&2, String>,
  +rest: Maybe<&2, String>,
  e: {R.refused(m) == True{} : Bool}
) -> {R.refused(Http.fault.or(m, _u => rest)) == True{} : Bool}:
  match m:
    case Some{why}:
      {==}
    case None{}:
      M1.eq.bit.absurd(&2, {R.refused(rest) == True{} : Bool}, e)
