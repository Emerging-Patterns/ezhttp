# While a head has not ended, the server keeps what arrives in its octets and
# looks at a piece without making all of it text: it searches the piece for a
# blank line, and reads its first 3 characters after the end kept of those
# before (`step.open.quiet`) and its last 3. That says a head goes on only
# when reading all of the piece would say so, and keeps what that would keep.
# So a head that has not ended costs about its own octets to hold, not a
# String's cell for each.
#
# That the search of a piece's octets finds a blank line when its text has one
# (bend-kit-bytes `Bytes.find`), and that the characters read are the piece's
# first and last, is not proved (src/server.bend).
#
# also rests on: laws/HeadInPiecesSearchedOnce.bend (what a quiet piece does)
import Base
import ../src/expect.bend as Expect
import ../src/http.bend as Http
import ../src/step.bend as Step

# LAW: a piece with no blank line of its own, quiet by its first 3 characters,
# is quiet by all of it
law open_quiet:
  for +tail: String
  for +text: String
  for +most: Nat
  for +octets: Nat
  for +own: {Http.NoCut{} == Http.divide(text, "\r\n\r\n") : Http.Cut}
  for +quiet: {True{} == Step.step.open.quiet(tail, String.take(text, 3n),
    False{}, octets) : Bool}
  {True{} == Step.step.stand.quiet(Step.Unended{tail, most}, text, octets)
    : Bool}

# LAW: the end kept, taken from the piece's last 3 characters, is the one
# taken from all of it
law open_kept:
  for +tail: String
  for +text: String
  for +most: Nat
  {Step.step.stand.more(Step.Unended{tail, most}, text)
    == Step.Unended{Step.step.tail(tail ++ Step.step.tail(text)), most}
    : Step.Stand}

# LAW: a first piece with no blank line, within a head's limit, stands as an
# unended head of which its end is kept
law first_open:
  for +raw: String
  for +most: Nat
  for +octets: Nat
  for +open: {Http.NoCut{} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +small: {True{} == Nat.is_lt(octets, Step.step.head.most()) : Bool}
  {Step.step.stand(Step.step.read.of(most, raw, octets))
    == Step.Unended{Step.step.tail(raw), most} : Step.Stand}

# LAW: and it is sent no `100 Continue`
law first_unasked:
  for +raw: String
  for +open: {Http.NoCut{} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  {Expect.expect.text(Step.Head{""}, raw) == False{} : Bool}

# LAW: a head that ends too far in, however it arrived, is one too large
law past_refused:
  for +most: Nat
  for +raw: String
  for +before: String
  for +after: String
  for +cut: {Http.Cut{before, after} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +past: {True{} == Step.step.head.past(String.length(before)) : Bool}
  {Step.step.refusal(most, raw) == Some{431} : Maybe<&2, U32>}
