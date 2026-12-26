# proofs of laws/SendDeadlineFits.bend
import Base
import ../src/wirespec.bend as Spec
import ../laws/SendDeadlineFits.bend as Laws

def Laws.send_given(ms, e):
  %e : {Spec.wire.ms.fit(ms, _) == ms : U32}
  {==}

def Laws.send_longest(ms, e):
  %e : {Spec.wire.ms.fit(ms, _) == 2147483647 : U32}
  {==}
