# A connection that could go on ends instead when somebody waits for it: when
# the serve takes no more connections, and returns once those it has are
# closed, or when every one of the `max` slots (laws/MaxZeroIsNoLimit.bend)
# is taken, so that the next client would wait for one. The server asks just
# before it writes a reply, whose head then says `Connection: close`
# (laws/ReplyEndsWhereItSays.bend), and each time it looks after an idle
# connection (laws/IdleConnectionIsClosed.bend). So idle connections do not
# keep a client out, and a serve of `limit` connections returns soon after
# the last request, whatever its clients keep open. A connection that the
# caller accepted itself (`server.conn`) makes room for nobody: it goes on
# for as long as its client and its handler let it.
#
# When the server asks, and what the channels then answer, is trusted in
# src/server.bend.
import Base
import ../src/next.bend as Next
import ../src/step.bend as Step

# LAW: a connection ends when the serve takes no more
law leaves_closing:
  for full: Bool
  {Step.step.leaves(True{}, full) == True{} : Bool}

# LAW: and when every slot is taken
law leaves_full:
  for closing: Bool
  {Step.step.leaves(closing, True{}) == True{} : Bool}

# LAW: and for neither reason otherwise
law leaves_not:
  for closing: Bool
  for full: Bool
  for e: {False{} == closing : Bool}
  for f: {False{} == full : Bool}
  {Step.step.leaves(closing, full) == False{} : Bool}

# LAW: a connection that leaves has nothing after its reply
law unless_ends:
  for n: Next.Next
  {Next.next.unless(True{}, n) == Next.Ends{} : Next.Next}

# LAW: one that does not goes on as it would
law unless_goes:
  for n: Next.Next
  {Next.next.unless(False{}, n) == n : Next.Next}

# LAW: an idle connection may be asked to end when there is a limit to the
# connections served at once, or a serve that waits for its connections
law pool_asks:
  for slots: Chan(Unit)
  for +max: U32
  for done: Chan(Unit)
  for +tracked: Bool
  for wait: U32
  for open: Chan(Unit)
  {Step.step.pool.asks(Step.step.pool(slots, max, done, tracked, wait, open))
    == Bool.or(U32.is_ne(max, 0), tracked) : Bool}

# LAW: the connection of a caller that accepts its own takes no slot, has
# nobody waiting for it, looks at the channel it was given, and has the `wait`
# it was given
law pool_alone:
  for +open: Chan(Unit)
  for +wait: Nat
  {Step.step.pool.alone(open, wait)
    == Step.Pool{open, False{}, open, False{}, wait, open, 0n, 75000n}
    : Step.Pool}

# LAW: so nobody asks it to end while it is idle
law alone_unasked:
  for +open: Chan(Unit)
  for wait: Nat
  {Step.step.pool.asks(Step.step.pool.alone(open, wait)) == False{} : Bool}
