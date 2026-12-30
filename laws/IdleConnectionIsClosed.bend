# A connection that is idle, from the end of a reply until the first octet of
# the next request, is waited on for `most` ms (75000) and no longer, whatever
# `wait` is (laws/ClientsGetBoundedTime.bend): then it is closed without an
# answer. RFC 9112 §9.5 leaves the time to the server. A 408 there would be
# read as the answer to a request the client sends just then. Nor is anything
# logged when the client closes an idle connection or it fails: no request is
# lost with it. Once a request has begun, it has the time and the answers
# every request has.
#
# A connection that may be asked to end (laws/ConnectionsMakeRoom.bend) is
# waited on for at most `look` ms (100) at a time, so that it sees it.
import Base
import ../src/step.bend as Step

# LAW: once a connection has been idle for `most` ms its time is over
law idle_over:
  for +most: Nat
  for +look: Nat
  for asks: Bool
  for +more: Nat
  {Step.step.idle.ms(most, look, asks, Nat.add(most, more)) == 0n : Nat}

# LAW: while it has time left, a receive waits for some of it
law idle_waits:
  for +spent: Nat
  for +left: Nat
  for +look: Nat
  for asks: Bool
  {Nat.is_eq(Step.step.idle.ms(Nat.add(spent, 1n+left), 1n+look, asks, spent),
    0n) == False{} : Bool}

# LAW: and for no more than is left of it
law idle_within:
  for +spent: Nat
  for +left: Nat
  for +look: Nat
  for asks: Bool
  {Nat.is_lt(left, Step.step.idle.ms(Nat.add(spent, left), look, asks, spent))
    == False{} : Bool}

# LAW: a connection that may be asked to end is not waited on for longer than
# `look`
law idle_looks:
  for +most: Nat
  for +look: Nat
  for +spent: Nat
  {Nat.is_lt(look, Step.step.idle.ms(most, look, True{}, spent)) == False{}
    : Bool}

# --- what the receive brought ---

# LAW: a deadline that passes (ETIMEDOUT, 110) leaves the connection as it is
law woke_still:
  for why: String
  {Step.step.woke(Fail{(110, why)}) == Step.Still{} : Step.Woke}

# LAW: any other failed receive is the end of it, and says nothing
law woke_failed:
  for +code: U32
  for why: String
  for e: {False{} == U32.is_eq(code, 110) : Bool}
  {Step.step.woke(Fail{(code, why)}) == Step.Gone{} : Step.Woke}

# LAW: so is the client's own close
law woke_closed:
  for +text: String
  for e: {True{} == String.is_empty(text) : Bool}
  {Step.step.woke(Done{text}) == Step.Gone{} : Step.Woke}

# LAW: octets are the start of the next request, all of them
law woke_begun:
  for +h: Char
  for +t: String
  {Step.step.woke(Done{SCon{h, t}}) == Step.Begun{SCon{h, t}} : Step.Woke}
