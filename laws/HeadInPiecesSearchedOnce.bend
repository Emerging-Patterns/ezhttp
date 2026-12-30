# While a request's head has not ended, a receive costs time in proportion to
# the octets it brought, not to those before them. The server keeps of such a
# request only the end of its text (`step.stand`; the pieces it received have
# all of it) and looks for the blank line in that and the new piece
# (`step.stand.quiet`). When that finds none, and the head is within its
# limit, the request stands where reading all of its text would leave it, is
# sent no `100 Continue`, and what is kept is what would be kept of all of it.
# Otherwise the pieces are put together, once, and read as before.
#
# also rests on: laws/RequestReadUntilWhole.bend (where a request stands),
# laws/ContinueIsSentWhenAsked.bend, laws/OversizedHeadsAreRefused.bend
import Base
import ../src/expect.bend as Expect
import ../src/http.bend as Http
import ../src/step.bend as Step

# --- a piece that leaves the head open ---

# LAW: the request stands where all its text so far would have it: the head
# has not ended, and it goes on
law quiet_stands:
  for +raw: String
  for +b: String
  for +most: Nat
  for +octets: Nat
  for +open: {Http.NoCut{} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +quiet: {True{} == Step.step.stand.quiet(Step.step.stand(Step.Reading{
    Step.Head{raw}, Step.Heading{}, most}), b, octets) : Bool}
  {Step.step.read.more(Step.Reading{Step.Head{raw}, Step.Heading{}, most}, b,
      octets)
    == Step.Reading{Step.Head{raw ++ b}, Step.Heading{}, most} : Step.Reading}

# LAW: and no blank line is in all of it, so the same holds for the next piece
law quiet_open:
  for +raw: String
  for +b: String
  for +most: Nat
  for +octets: Nat
  for +open: {Http.NoCut{} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +quiet: {True{} == Step.step.stand.quiet(Step.step.stand(Step.Reading{
    Step.Head{raw}, Step.Heading{}, most}), b, octets) : Bool}
  {Http.NoCut{} == Http.divide(raw ++ b, "\r\n\r\n") : Http.Cut}

# LAW: what is kept is what would be kept of all of it
law quiet_kept:
  for +raw: String
  for +b: String
  for +most: Nat
  {Step.step.stand.more(Step.step.stand(Step.Reading{Step.Head{raw},
      Step.Heading{}, most}), b)
    == Step.step.stand(Step.Reading{Step.Head{raw ++ b}, Step.Heading{}, most})
    : Step.Stand}

# LAW: it asks for no `100 Continue`
law quiet_unasked:
  for +raw: String
  for +b: String
  for +most: Nat
  for +octets: Nat
  for +open: {Http.NoCut{} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +quiet: {True{} == Step.step.stand.quiet(Step.step.stand(Step.Reading{
    Step.Head{raw}, Step.Heading{}, most}), b, octets) : Bool}
  {Expect.expect.text(Step.Head{raw}, b) == False{} : Bool}

# --- any other piece is read from all of the request ---

# LAW: what was kept of an unended head, with all its text, is where it stood
law unended_read:
  for +raw: String
  for +most: Nat
  {Step.step.stand.reading(Step.step.stand(Step.Reading{Step.Head{raw},
      Step.Heading{}, most}), _u => raw)
    == Step.Reading{Step.Head{raw}, Step.Heading{}, most} : Step.Reading}

# LAW: a request past its head is kept as it stands, and nothing of its text
# is asked for
law past_read:
  for +h: Http.Hear
  for +g: Step.Gate
  for +most: Nat
  for text: Unit -> String
  {Step.step.stand.reading(Step.step.stand(Step.Reading{Step.Body{h}, g, most}),
      text)
    == Step.Reading{Step.Body{h}, g, most} : Step.Reading}

# whether a request past its head waits inside a line of its chunked body with
# its limit not reached: of such a one, too, only the line's end is kept
# (laws/ChunkLineInPiecesSearchedOnce.bend)
def in_line(h: Http.Hear, g: Step.Gate) -> Bool:
  match h g:
    case Http.Walking{Http.Hold{1n+f, rest}} Step.Open{cap}:
      True{}
    case _ _:
      False{}

# LAW: and no other such request is passed by without being read
law past_heard:
  for +h: Http.Hear
  for +g: Step.Gate
  for +most: Nat
  for +b: String
  for +octets: Nat
  for none: {False{} == in_line(h, g) : Bool}
  {Step.step.stand.quiet(Step.step.stand(Step.Reading{Step.Body{h}, g, most}),
      b, octets) == False{} : Bool}

# LAW: nor is a head that has had its limit
law long_heard:
  for +raw: String
  for +most: Nat
  for +b: String
  for +octets: Nat
  for big: {Nat.is_lt(octets, 65536n) == False{} : Bool}
  {Step.step.stand.quiet(Step.step.stand(Step.Reading{Step.Head{raw},
      Step.Heading{}, most}), b, octets) == False{} : Bool}

# LAW: the limit on the body is kept either way
law most_kept:
  for +r: Step.Reading
  {Step.step.stand.most(Step.step.stand(r)) == Step.step.read.most(r) : Nat}
