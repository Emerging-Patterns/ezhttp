# proofs of laws/HeaderLineCutAtItsColon.bend
import Base
import ../laws/HeaderLineCutAtItsColon.bend as Laws
import ./lemmas/ColonCut.bend as Colon

def Laws.cut(s):
  Colon.cut(s)
