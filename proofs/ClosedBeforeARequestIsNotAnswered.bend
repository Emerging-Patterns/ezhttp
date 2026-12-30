# proofs of laws/ClosedBeforeARequestIsNotAnswered.bend
import Base
import ../src/step.bend as Step
import ../laws/ClosedBeforeARequestIsNotAnswered.bend as Laws

def Laws.nothing_over(_raw, e):
  %e : {Step.step.closed(_) == Step.Over{} : Step.Heard}
  {==}

def Laws.something_read(_h, _t):
  {==}
