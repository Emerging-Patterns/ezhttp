# A server reads a plain head in one pass over its text (src/headscan.bend),
# and then asks nothing of its lines: what comes after the head, whether the
# client speaks HTTP/1.0, the request of a head with nothing to wait for and
# what is held of one whose body has arrived all come from what that pass
# found. Each is what the server would have made of the head's lines
# (src/held.bend), for every text the pass reads; a head it does not read is
# read from its lines as before, so no head is taken or refused differently.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/held.bend as Held
import ../src/expect.bend as Expect
import ../src/headscan.bend as Head

# LAW: a head the pass reads is refused for nothing
law unrefused:
  for +before: String
  for +r: Head.Read
  for e: {Some{r} == Head.read(before) : Maybe<&2, Head.Read>}
  {Http.head.fault.quick(before, String.lines(before)) == None{}
    : Maybe<&2, String>}

# LAW: what comes after a head the pass reads is what its lines say
law ahead:
  for +before: String
  for +r: Head.Read
  for e: {Some{r} == Head.read(before) : Maybe<&2, Head.Read>}
  {Held.held.ahead.of(Held.Head{before, String.lines(before),
      Http.head.fault.quick(before, String.lines(before))})
    == Head.ahead(r) : Held.Ahead}

# LAW: and so is the client's version
law old:
  for +before: String
  for +r: Head.Read
  for e: {Some{r} == Head.read(before) : Maybe<&2, Head.Read>}
  {Step.step.old(String.lines(before)) == Head.old(r) : Bool}

# LAW: the request of a head with nothing to wait for, and what comes after
# it, are the ones its lines give
law heard:
  for +before: String
  for +r: Head.Read
  for +after: String
  for e: {Some{r} == Head.read(before) : Maybe<&2, Head.Read>}
  {Held.held.alone.of(Held.Head{before, String.lines(before),
      Http.head.fault.quick(before, String.lines(before))}, after)
    == Head.heard(r, after) : Step.Heard}

# LAW: as is what is held of a request whose body has arrived
law whole:
  for +before: String
  for +r: Head.Read
  for +at: U32
  for +size: Nat
  for body: Bytes.Bytes
  for +left: String
  for e: {Some{r} == Head.read(before) : Maybe<&2, Head.Read>}
  {Held.held.whole(Held.Want{before, String.lines(before), at, size}, body,
      left)
    == Head.whole(r, body, left) : Held.Held}

# LAW: whether `100 Continue` is owed to a client that has sent its head alone
law expects:
  for +before: String
  for +r: Head.Read
  for e: {Some{r} == Head.read(before) : Maybe<&2, Head.Read>}
  {Expect.expect.head(before, String.lines(before), "") == Head.expects(r)
    : Bool}

# LAW: whether its body is read off its octets as chunks
law chunked:
  for +before: String
  for +r: Head.Read
  for e: {Some{r} == Head.read(before) : Maybe<&2, Head.Read>}
  {Held.held.chunked(Held.Head{before, String.lines(before),
      Http.head.fault.quick(before, String.lines(before))})
    == Head.chunked(r) : Bool}

# LAW: and what is held of one that was, its body arrived
law chunks:
  for +before: String
  for +r: Head.Read
  for +at: U32
  for +size: Nat
  for body: Bytes.Bytes
  for +left: Maybe<&2, String>
  for e: {Some{r} == Head.read(before) : Maybe<&2, Head.Read>}
  {Held.held.chunked.whole(Held.Want{before, String.lines(before), at, size},
      body, left)
    == Head.chunks(r, body, left) : Held.Held}
