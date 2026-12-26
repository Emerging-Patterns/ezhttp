# A server may close a kept connection at any moment, also just as a request
# goes out on it (RFC 9112 §9.3.1). So a GET that went over a kept connection
# and lost it before one octet of an answer came back is made once more, on a
# new connection (`keep.again`). It is never made again when it went over a
# new connection, so there are at most two tries; nor once an octet of an
# answer has arrived; nor when it ran out of time, so a caller's timeout is
# not waited out twice. Only GETs go over kept connections (src/pool.bend),
# and a GET is safe to repeat (laws/MethodsSafeAndIdempotent.bend, RFC 9110
# §9.2.2).
#
# also rests on: laws/MethodsSafeAndIdempotent.bend
import Base
import ../src/keep.bend as Keep

# LAW: a request that went over a new connection is not made again
law again_new:
  for got: Nat
  for late: Bool
  {Keep.keep.again(False{}, got, late) == False{} : Bool}

# LAW: one that had an octet of an answer is not made again
law again_answered:
  for kept: Bool
  for +got: Nat
  for late: Bool
  {Keep.keep.again(kept, 1n+got, late) == False{} : Bool}

# LAW: one that ran out of time is not made again
law again_late:
  for kept: Bool
  for got: Nat
  {Keep.keep.again(kept, got, True{}) == False{} : Bool}

# LAW: one that lost its kept connection with no answer and time to spare is
law again_lost:
  for late: Bool
  for e: {False{} == late : Bool}
  {Keep.keep.again(True{}, 0n, late) == True{} : Bool}
