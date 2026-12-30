# For every slots channel, `max`, done channel, tracking, `wait` and open
# channel, the pool a serve hands its forks (`step.pool`) is limited exactly
# when `max` is not 0, so `max` 0 is no concurrency limit, a limited serve
# joins its forks on the done channel it made the pool with, its forks give a
# client the `wait` it was made with (laws/ClientsGetBoundedTime.bend), and
# they look at the open channel it was made with for whether the serve takes
# more connections (laws/ConnectionsMakeRoom.bend). What the forks do with the
# pool is effects (trusted in src/server.bend).
import Base
import ../src/step.bend as Step

# LAW: a pool is limited exactly when max is not 0
law pool_limited:
  for slots: Chan(Unit)
  for +max: U32
  for done: Chan(Unit)
  for tracked: Bool
  for wait: U32
  for open: Chan(Unit)
  {Step.step.pool.limited(Step.step.pool(slots, max, done, tracked, wait, open))
    == U32.is_ne(max, 0) : Bool}

# LAW: a pool's forks say they are done on the channel it was made with
law pool_done:
  for slots: Chan(Unit)
  for +max: U32
  for done: Chan(Unit)
  for tracked: Bool
  for wait: U32
  for open: Chan(Unit)
  {Step.step.pool.done(Step.step.pool(slots, max, done, tracked, wait, open))
    == done : Chan(Unit)}

# LAW: a pool's forks give a client the wait it was made with
law pool_wait:
  for slots: Chan(Unit)
  for max: U32
  for done: Chan(Unit)
  for tracked: Bool
  for wait: U32
  for open: Chan(Unit)
  {Step.step.pool.wait(Step.step.pool(slots, max, done, tracked, wait, open))
    == U32.to_nat(wait) : Nat}

# LAW: a pool's forks look at the open channel it was made with
law pool_open:
  for slots: Chan(Unit)
  for max: U32
  for done: Chan(Unit)
  for tracked: Bool
  for wait: U32
  for open: Chan(Unit)
  {Step.step.pool.open(Step.step.pool(slots, max, done, tracked, wait, open))
    == open : Chan(Unit)}
