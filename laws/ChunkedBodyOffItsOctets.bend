# A chunked request body read off its octets (src/chunkline.bend) is read as
# the same body read as text (RFC 9112 §7.1). For every head that frames its
# body by chunks, every body after it, whole, cut short, refused or followed
# by the next request, and every limit on bodies, what all of the text reads
# as once nothing more of it is to come (`step.asked.within`) is what the
# state the machine stopped in makes of it: the same request with the same
# body, or the same reason it is bad, or the same refusal for its size, and
# the same octets left for the next request, or none. With
# laws/ChunkedStateInPieces.bend, the pieces a body arrives in do not matter.
#
# A body of more octets than a connection follows chunks through
# (`next.most`) is left out.
#
# And while the machine has not stopped in a body, the server has not all of
# the request as text either (`step.wait.done`): it is never still waiting for
# octets of a body that, read as text, has all arrived.
#
# also rests on: laws/HeadSearchedInItsOctets.bend (a head is refused for its
# size before its body is read)
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../src/held.bend as Held
import ../src/chunkline.bend as Line
import ./defs/ChunkedReading.bend as D

# LAW (RFC 9112 §7.1): a chunked body is read off its octets as it is read as
# text
law chunked_read:
  for +raw: String
  for +before: String
  for +body: String
  for +most: Nat
  for +n: Nat
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{}
    == Step.step.head.past(String.length(before)) : Bool}
  for +e_most: {True{}
    == Nat.is_le(String.length(body), Next.next.most()) : Bool}
  for +e_all: {True{} == Nat.is_le(String.length(body), n) : Bool}
  {Step.step.asked.within(most, raw, n)
    == D.reading(most, Http.head.open(before), body, n) : Step.Heard}

# LAW: a body the machine has not stopped in is not all there as text
law chunked_unfinished:
  for +raw: String
  for +before: String
  for +body: String
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_open: {False{}
    == Line.scan.stops(Line.scan.text(body, Line.scan.start())) : Bool}
  {Step.step.wait.done(Step.step.wait.of(raw)) == False{} : Bool}
