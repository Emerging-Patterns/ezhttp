# proofs of laws/KeptRequestAskedAgainOnce.bend
import Base
import ../src/keep.bend as Keep
import ../laws/KeptRequestAskedAgainOnce.bend as Laws
import ./lemmas/CorsBool.bend as Bools

def Laws.again_new(_got, _late):
  {==}

def Laws.again_answered(kept, _got, _late):
  Bools.and_false(kept)

def Laws.again_late(kept, got):
  %Equal.sym(Bool, Bool.and(Nat.is_eq(got, 0n), False{}), False{},
    Bools.and_false(Nat.is_eq(got, 0n))) : {Bool.and(kept, _) == False{} : Bool}
  Bools.and_false(kept)

def Laws.again_lost(late, e):
  %e : {Bool.not(_) == True{} : Bool}
  {==}
