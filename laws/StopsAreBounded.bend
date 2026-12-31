# A serve with no end that is told to stop (SIGTERM or SIGINT) takes no new
# connections, answers the requests it has begun, and returns. From then each
# reply it writes says `Connection: close` (laws/ConnectionsMakeRoom.bend). A
# connection that waits for a request is still answered for 100 ms, or the
# whole limit when that is shorter; then it is ended. One with a request under
# way is left until the limit. At the limit every connection still open is
# shut, and 500 ms later the serve returns whatever is left; with nothing open
# it returns at once. Until a signal comes, and in a serve that does not stop,
# nothing is different.
#
# Trusted, not proved: the effects of src/stop.bend (catching the signal,
# accepting what is queued until the queue is once empty and then ending the
# listener, finding the connections that wait,
# shutting, the timer that ends a process still running 1 s after the limit),
# and what src/server.bend does with them: that it does what each verdict
# says, asks for the flag before each reply of a serve with no end, accepts
# nothing once the stop's accept says so, and accepts as before in a serve
# that does not stop. Those depend on foreign effects, which no law reaches.
# Only Linux stops.
import Base
import ../src/step.bend as Step

# LAW: with nothing open the stop is over, whatever the stage and the time
law ends_when_empty:
  for s: Step.Stage
  for limit: U32
  for elapsed: U32
  for open: U32
  for e: {True{} == U32.is_eq(open, 0) : Bool}
  {Step.step.stop.next(s, limit, elapsed, open) == Step.Halted{} : Step.Halt}

# LAW: with something open, nothing is cut before the stage is over
law waits_until_due:
  for +s: Step.Stage
  for +limit: U32
  for elapsed: U32
  for open: U32
  for e: {False{} == U32.is_eq(open, 0) : Bool}
  for d: {False{} == U32.is_ge(elapsed, Step.step.stop.over(s, limit)) : Bool}
  {Step.step.stop.next(s, limit, elapsed, open)
    == Step.Waits{Step.step.stop.over(s, limit)} : Step.Halt}

# LAW: once it is over, the stage's own end comes
law cuts_when_due:
  for +s: Step.Stage
  for +limit: U32
  for elapsed: U32
  for open: U32
  for e: {False{} == U32.is_eq(open, 0) : Bool}
  for d: {True{} == U32.is_ge(elapsed, Step.step.stop.over(s, limit)) : Bool}
  {Step.step.stop.next(s, limit, elapsed, open)
    == Step.step.stop.cuts(s) : Step.Halt}

# LAW: the second, over at the limit, shuts every one and moves to the third
law second_cuts_all:
  for limit: U32
  {(Step.step.stop.cuts(Step.Waiting{}), Step.step.stop.then(Step.Waiting{}),
    Step.step.stop.over(Step.Waiting{}, limit))
    == (Step.CutsAll{}, (Step.Cutting{}, limit))
    : Step.Halt & Step.Stage & U32}

# LAW: and the third is the end
law third_ends:
  for limit: U32
  {(Step.step.stop.cuts(Step.Cutting{}), Step.step.stop.over(Step.Cutting{}, limit))
    == (Step.Halted{}, U32.add(limit, 500)) : Step.Halt & U32}

# LAW: the first stage is over 100 ms after the signal: it ends the
# connections that wait, only those, and moves to the second
law grace:
  for limit: U32
  for e: {False{} == U32.is_lt(limit, 100) : Bool}
  {(Step.step.stop.cuts(Step.Answering{}),
    Step.step.stop.then(Step.Answering{}),
    Step.step.stop.over(Step.Answering{}, limit))
    == (Step.CutsIdle{}, (Step.Waiting{}, 100)) : Step.Halt & Step.Stage & U32}

# LAW: or for the whole limit when that is shorter
law grace_within_limit:
  for limit: U32
  for e: {True{} == U32.is_lt(limit, 100) : Bool}
  {Step.step.stop.over(Step.Answering{}, limit) == limit : U32}

# LAW: with no stop asked, only a full serve ends a connection
law unasked_as_before:
  for full: Bool
  {Step.step.leaves(False{}, full) == full : Bool}
