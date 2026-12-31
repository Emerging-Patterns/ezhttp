# A connection that is idle, from the end of a reply until the first octet of
# the next request, is waited on for `most` ms and no longer, whatever `wait`
# is (laws/ClientsGetBoundedTime.bend): then it is closed without an answer.
# `most` is 75000, or what the program named before the serve began
# (http.idle.within); one over 2147483647, the longest a receive takes, is
# that. With 0 no connection is kept: every reply ends its connection and
# says so. RFC 9112 §9.5 leaves the time to the server. A 408 there would be
# read as the answer to a request the client sends just then. Nor is anything
# logged when the client closes an idle connection or it fails: no request is
# lost with it. Once a request has begun, it has the time and the answers
# every request has.
#
# A connection that may be asked to end (laws/ConnectionsMakeRoom.bend) is
# waited on for at most `look` ms (100) at a time, so that it sees it.
#
# Trusted, not proved: src/idle.bend, its C and JS, gives back the time the
# program named, or the one asked for when it named none; and src/server.bend
# gives it to the pool of each serve, counts an idle connection's time from
# the reply, and gives a request that has begun the pool's `wait`.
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

# LAW: a connection that nothing has come over yet is waited on for the whole
# of its time
law idle_whole:
  for +most: Nat
  for look: Nat
  {Step.step.idle.ms(most, look, False{}, 0n) == most : Nat}

# --- the time a serve is given ---

# LAW: a serve's pool takes the time the program named, cut as below
law named_time:
  for pool: Step.Pool
  for +ms: U32
  {Step.step.pool.idle(Step.step.pool.idling(pool, ms))
    == U32.to_nat(Step.step.idle.cut(ms)) : Nat}

# LAW: a time a receive takes is not cut
law time_taken:
  for +ms: U32
  for e: {True{} == U32.is_le(ms, 2147483647) : Bool}
  {Step.step.idle.cut(ms) == ms : U32}

# LAW: a longer one is the longest one
law time_cut:
  for +ms: U32
  for e: {False{} == U32.is_le(ms, 2147483647) : Bool}
  {Step.step.idle.cut(ms) == 2147483647 : U32}

# LAW: and the pool is otherwise as it was, `wait` among the rest
law time_only:
  for +pool: Step.Pool
  for +ms: U32
  {Step.step.pool.wait(Step.step.pool.idling(pool, ms))
    == Step.step.pool.wait(pool) : Nat}
  & {Step.step.pool.most(Step.step.pool.idling(pool, ms))
    == Step.step.pool.most(pool) : Nat}
  & {Step.step.pool.limited(Step.step.pool.idling(pool, ms))
    == Step.step.pool.limited(pool) : Bool}
  & {Step.step.pool.asks(Step.step.pool.idling(pool, ms))
    == Step.step.pool.asks(pool) : Bool}
  & {Step.step.pool.done(Step.step.pool.idling(pool, ms))
    == Step.step.pool.done(pool) : Chan(Unit)}
  & {Step.step.pool.open(Step.step.pool.idling(pool, ms))
    == Step.step.pool.open(pool) : Chan(Unit)}

# LAW: with no idle time every connection leaves after its reply
law none_kept:
  for leaves: Bool
  {Step.step.leaves.idle(0n, leaves) == True{} : Bool}

# LAW: with any, whether it leaves is as without this rule
law some_kept:
  for less: Nat
  for leaves: Bool
  {Step.step.leaves.idle(1n+less, leaves) == leaves : Bool}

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
