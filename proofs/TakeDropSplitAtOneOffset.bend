# proofs of laws/TakeDropSplitAtOneOffset.bend
import Base
import ../src/http.bend as Http
import ../laws/OneOctetPerChar.bend as L1
import ../laws/TakeDropSplitAtOneOffset.bend as Laws
import ./lemmas/OctetTakeDrop.bend as M1

def Laws.utf8_split(s, n):
  +whole = s
  %Equal.sym(String, Http.octs.take(whole, n), String.take(whole, n),
    L1.octs_take(whole, n))
    : {String.append(_, Http.octs.drop(whole, n)) == whole : String}
  %Equal.sym(String, Http.octs.drop(whole, n), String.drop(whole, n),
    L1.octs_drop(whole, n))
    : {String.append(String.take(whole, n), _) == whole : String}
  M1.take_drop(whole, n)
