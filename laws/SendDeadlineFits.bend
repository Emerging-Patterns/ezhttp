# Every send of an exchange, plain or over TLS, is bounded by the exchange's
# deadline (`wire.ms.send`): exactly it when it is at most 2147483647 ms, and
# 2147483647 ms (about 24 days) when it is longer, since bend-kit-wire
# refuses a longer deadline for a send.
#
# also rests on: laws/DeadlineIsTimeout.bend, laws/TimeoutZeroIsOneMs.bend
import Base
import ../src/wirespec.bend as Spec

# LAW: a deadline a send takes is the one it gets, unchanged
law send_given:
  for +ms: U32
  for e: {True{} == U32.is_le(ms, 2147483647) : Bool}
  {Spec.wire.ms.send(ms) == ms : U32}

# LAW: a longer deadline is the longest one a send takes
law send_longest:
  for +ms: U32
  for e: {False{} == U32.is_le(ms, 2147483647) : Bool}
  {Spec.wire.ms.send(ms) == 2147483647 : U32}
