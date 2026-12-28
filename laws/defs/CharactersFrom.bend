# whether a string holds only characters of a set
import Base
import ./CharacterAbsent.bend as Absent

# whether each character of a string is somewhere in a set
def only(s: String, +set: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{+c, t}:
      Bool.and(Bool.not(Absent.avoids(set, c)), only(t, set))
