# proofs of laws/ConnectionsMakeRoom.bend
import Base
import ../src/step.bend as Step
import ../laws/ConnectionsMakeRoom.bend as Laws
import ./lemmas/WalksOverAppendedText.bend as W

def Laws.leaves_closing(full):
  {==}

def Laws.leaves_full(closing):
  W.or_true(closing)

def Laws.leaves_not(closing, full, e, f):
  %e : {Bool.or(_, full) == False{} : Bool}
  Equal.sym(Bool, False{}, full, f)

def Laws.unless_ends(n):
  {==}

def Laws.unless_goes(n):
  {==}

def Laws.pool_asks(slots, max, done, tracked, wait, open):
  {==}

def Laws.pool_alone(open, wait):
  {==}

def Laws.alone_unasked(open, wait):
  {==}
