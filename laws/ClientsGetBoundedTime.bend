# For every `wait` other than 0, a client gets `wait` ms and 2 ms more for
# each octet: that is the deadline of each receive of a request, less the
# time gone by since the server began to read it, and of each send of a
# reply, which takes at most `most` (65536) octets, a longer reply going out
# in several. The server begins to read a connection's first request when the
# connection's fork begins, and each one after it once some of its octets are
# there (how long it waits for those: laws/IdleConnectionIsClosed.bend). So a
# client that sends nothing, or a few octets now and then, or stops reading
# its reply, holds a connection for a bounded time, and one that keeps up 500
# octets a second is not cut off, however large the body. With `wait` 0 there
# is no such limit.
#
# The deadline a receive is given is never 0, which would be none: once the
# time is over it is 1 ms, so octets that have arrived already are still
# read. No deadline is over 2^31 - 1 ms (`longest`), the most bend-kit-wire
# takes.
#
# A receive whose deadline passes with part of a request there is answered
# 408 (RFC 9110 §15.5.9). With nothing there, on a connection that has carried
# no request yet, the client asked for nothing: the connection is closed and
# logged as `ezhttp: read: <why>`, as every other failed receive of a request
# is, with or without part of it. That the effects keep their deadlines is
# trusted in src/server.bend.
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step

# --- the deadline of a receive ---

# LAW: a request has `wait` ms and 2 ms for each octet received: once `spent`
# ms of them have gone by, the next receive gets the `left` that remain
law recv_left:
  for +longest: Nat
  for +w: Nat
  for +octets: Nat
  for +spent: Nat
  for +left: Nat
  for e: {Nat.add(1n+w, Nat.add(octets, octets)) == Nat.add(spent, 1n+left)
    : Nat}
  for f: {Nat.is_lt(longest, 1n+left) == False{} : Bool}
  {Step.step.recv.ms(longest, 1n+w, spent, octets) == 1n+left : Nat}

# LAW: a client that has sent nothing is waited for `wait` ms and no longer
law recv_silent:
  for +longest: Nat
  for +w: Nat
  for f: {Nat.is_lt(longest, 1n+w) == False{} : Bool}
  {Step.step.recv.ms(longest, 1n+w, 0n, 0n) == 1n+w : Nat}

# LAW: once all of a request's time is over, a receive takes only what has
# arrived already: it gets 1 ms
law recv_over:
  for +longest: Nat
  for +w: Nat
  for +octets: Nat
  for +more: Nat
  {Step.step.recv.ms(longest, 1n+w,
    Nat.add(Nat.add(1n+w, Nat.add(octets, octets)), more), octets) == 1n : Nat}

# LAW: with a `wait` other than 0 a receive always has a deadline
law recv_bounded:
  for +most: Nat
  for +w: Nat
  for +spent: Nat
  for +octets: Nat
  {Nat.is_eq(Step.step.recv.ms(1n+most, 1n+w, spent, octets), 0n)
    == False{} : Bool}

# LAW: no receive gets longer than the longest deadline
law recv_longest:
  for +most: Nat
  for +wait: Nat
  for +spent: Nat
  for +octets: Nat
  {Nat.is_lt(1n+most, Step.step.recv.ms(1n+most, wait, spent, octets))
    == False{} : Bool}

# LAW: with a `wait` of 0 a receive has no deadline
law recv_unlimited:
  for +longest: Nat
  for +spent: Nat
  for +octets: Nat
  {Step.step.recv.ms(longest, 0n, spent, octets) == 0n : Nat}

# --- the time of one request ---

# LAW: a request's time is counted from when the server began to read it, and
# by the octets received
law time_ms:
  for +longest: Nat
  for +wait: Nat
  for +since: Nat
  for +spent: Nat
  for +octets: Nat
  {Step.step.time.ms(longest, Step.Time{wait, since, octets},
    Nat.add(since, spent))
    == Step.step.recv.ms(longest, wait, spent, octets) : Nat}

# LAW: text that arrives adds each of its octets, and nothing else changes
law time_more:
  for +wait: Nat
  for +since: Nat
  for +octets: Nat
  for text: String
  {Step.step.time.more(Step.Time{wait, since, octets}, text)
    == Step.Time{wait, since, Nat.add(String.length(text), octets)} : Step.Time}

# --- the deadline of a send ---

# LAW: a reply's octets have the time a request's have
law send_ms:
  for +longest: Nat
  for +w: Nat
  for +octets: Nat
  {Step.step.send.ms(longest, 1n+w, octets)
    == Step.step.recv.ms(longest, 1n+w, 0n, octets) : Nat}

# LAW: with a `wait` of 0 a send gets the longest deadline there is
law send_unlimited:
  for +longest: Nat
  for +octets: Nat
  {Step.step.send.ms(longest, 0n, octets) == longest : Nat}

# LAW: no send takes more octets than the most one takes
law piece_fits:
  for +most: Nat
  for +left: Nat
  {Nat.is_lt(most, Step.step.piece(most, left)) == False{} : Bool}

# LAW: while octets are left, the next send takes some
law piece_some:
  for +most: Nat
  for +left: Nat
  {Nat.is_eq(Step.step.piece(1n+most, 1n+left), 0n) == False{} : Bool}

# LAW: the octets a send takes and those left after it are all that were left
law piece_rest:
  for +most: Nat
  for +left: Nat
  {Nat.add(Step.step.piece(most, left), Step.step.piece.rest(most, left))
    == left : Nat}

# --- when the time is over ---

# LAW (RFC 9110 §15.5.9): a deadline that passes (ETIMEDOUT, 110) with part of
# a request there is answered 408
law late_answered:
  for +wait: Nat
  for +since: Nat
  for +octets: Nat
  for why: String
  {Step.step.heard(110, why, Step.Time{wait, since, 1n+octets})
    == Step.Late{Http.Reply{408, [], "the request did not arrive in time"}}
    : Step.Heard}

# LAW: a client that sent nothing is not answered: its connection is lost
# with the line `ezhttp: read: <why>`
law silent_closed:
  for +code: U32
  for +wait: Nat
  for +since: Nat
  for why: String
  {Step.step.heard(code, why, Step.Time{wait, since, 0n})
    == Step.Failed{"ezhttp: read: " ++ why} : Step.Heard}

# LAW: any other failed receive loses the connection with the same line,
# however much has arrived
law failed_closed:
  for +code: U32
  for e: {False{} == U32.is_eq(code, 110) : Bool}
  for why: String
  for t: Step.Time
  {Step.step.heard(code, why, t) == Step.Failed{"ezhttp: read: " ++ why}
    : Step.Heard}
