# While a size line or the trailer section of a chunked body (RFC 9112 §7.1)
# has not ended, a receive costs time in proportion to the octets it brought,
# not to those of the line before them. The server keeps of such a request the
# end of the line and how many octets it has (`step.stand`), with the line's
# own pieces, not those of the body before it. It looks for what ends the line
# in that end and the new piece (`step.stand.quiet`). When that finds none,
# the line is within 65536 octets and the body within its limit, the request
# stands where reading all of the line would leave it, and what is kept is
# what would be kept of it. Otherwise the line's pieces are put together,
# once, and the piece is read as before, so a line or a body is refused at the
# octet it was (laws/OversizedHeadsAreRefused.bend,
# laws/OversizedBodiesAreRefused.bend).
#
# also rests on: laws/RequestReadUntilWhole.bend (where a request stands),
# laws/JoinedPiecesAreText.bend
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/wirespec.bend as Spec

# a request that waits for the rest of a line, `rest` of it there
def holds(rest: String, fuel: Nat, cap: Nat, most: Nat) -> Step.Reading:
  Step.Reading{Step.Body{Http.Walking{Http.Hold{1n+fuel, rest}}},
    Step.Open{cap}, most}

# what is kept of one inside a size line, its pieces the last first
def size_line(
  +line: List<&2, String>,
  fuel: Nat,
  cap: Nat,
  most: Nat
) -> Step.Stand:
  Step.Unline{"\r\n", Step.step.tail(Spec.wire.join(line)),
    String.length(Spec.wire.join(line)), fuel, line, cap, most}

# what is kept of one inside a trailer section, `after` the size line's CRLF
def trailer_line(
  after: String,
  +line: List<&2, String>,
  fuel: Nat,
  cap: Nat,
  most: Nat
) -> Step.Stand:
  Step.Unline{"\r\n\r\n", Step.step.tail("\r\n" ++ after),
    String.length(Spec.wire.join(line)), fuel, line, cap, most}

# --- what is first kept ---

# LAW: of a size line that has not ended, the line as its one piece
law size_kept:
  for +rest: String
  for +fuel: Nat
  for +cap: Nat
  for +most: Nat
  for +open: {Http.NoCut{} == Http.divide(rest, "\r\n") : Http.Cut}
  {Step.step.stand(holds(rest, fuel, cap, most))
    == size_line([rest], fuel, cap, most) : Step.Stand}
  & {False{} == String.contains(rest, "\r\n") : Bool}

# LAW: and of a trailer section that has not
law trailer_kept:
  for +rest: String
  for +before: String
  for +after: String
  for +fuel: Nat
  for +cap: Nat
  for +most: Nat
  for +cut: {Http.Cut{before, after} == Http.divide(rest, "\r\n") : Http.Cut}
  {Step.step.stand(holds(rest, fuel, cap, most))
    == trailer_line(after, [rest], fuel, cap, most) : Step.Stand}

# LAW: what is kept of a line, its pieces put together, is where it stood
law line_read:
  for +pat: String
  for +end: String
  for +size: Nat
  for +fuel: Nat
  for +line: List<&2, String>
  for +cap: Nat
  for +most: Nat
  for text: Unit -> String
  {Step.step.stand.reading(
      Step.Unline{pat, end, size, fuel, line, cap, most}, text)
    == holds(Spec.wire.join(line), fuel, cap, most) : Step.Reading}

# --- a piece that leaves a size line open ---

# LAW: the request stands where all of the line would have it
law size_stands:
  for +line: List<&2, String>
  for +b: String
  for +fuel: Nat
  for +cap: Nat
  for +most: Nat
  for +octets: Nat
  for +open: {False{} == String.contains(Spec.wire.join(line), "\r\n") : Bool}
  for +quiet: {True{} == Step.step.stand.quiet(
    size_line(line, fuel, cap, most), b, octets) : Bool}
  {Step.step.read.more(holds(Spec.wire.join(line), fuel, cap, most), b, octets)
    == holds(Spec.wire.join(b <> line), Nat.add(String.length(b), fuel), cap,
      most) : Step.Reading}

# LAW: what is kept is what would be kept of all of it, and no CRLF is in it,
# so the same holds for the next piece
law size_goes_on:
  for +line: List<&2, String>
  for +b: String
  for +fuel: Nat
  for +cap: Nat
  for +most: Nat
  for +octets: Nat
  for +open: {False{} == String.contains(Spec.wire.join(line), "\r\n") : Bool}
  for +quiet: {True{} == Step.step.stand.quiet(
    size_line(line, fuel, cap, most), b, octets) : Bool}
  {Step.step.stand.more(size_line(line, fuel, cap, most), b)
    == size_line(b <> line, Nat.add(String.length(b), fuel), cap, most)
    : Step.Stand}
  & {False{} == String.contains(Spec.wire.join(b <> line), "\r\n") : Bool}

# --- a piece that leaves a trailer section open ---

# LAW: the request stands where all of the section would have it
law trailer_stands:
  for +line: List<&2, String>
  for +before: String
  for +after: String
  for +b: String
  for +fuel: Nat
  for +cap: Nat
  for +most: Nat
  for +octets: Nat
  for +cut: {Http.Cut{before, after}
    == Http.divide(Spec.wire.join(line), "\r\n") : Http.Cut}
  for +well: {True{} == Http.hex.well(Http.chunks.token(before)) : Bool}
  for +last: {True{} == Nat.is_eq(Http.hexlen(before), 0n) : Bool}
  for +open: {False{} == Http.chunks.trailer(after) : Bool}
  for +quiet: {True{} == Step.step.stand.quiet(
    trailer_line(after, line, fuel, cap, most), b, octets) : Bool}
  {Step.step.read.more(holds(Spec.wire.join(line), fuel, cap, most), b, octets)
    == holds(Spec.wire.join(b <> line), Nat.add(String.length(b), fuel), cap,
      most) : Step.Reading}

# LAW: what is kept is what would be kept of all of it, its size line is the
# same and it has not ended, so the same holds for the next piece
law trailer_goes_on:
  for +line: List<&2, String>
  for +before: String
  for +after: String
  for +b: String
  for +fuel: Nat
  for +cap: Nat
  for +most: Nat
  for +octets: Nat
  for +cut: {Http.Cut{before, after}
    == Http.divide(Spec.wire.join(line), "\r\n") : Http.Cut}
  for +open: {False{} == Http.chunks.trailer(after) : Bool}
  for +quiet: {True{} == Step.step.stand.quiet(
    trailer_line(after, line, fuel, cap, most), b, octets) : Bool}
  {Step.step.stand.more(trailer_line(after, line, fuel, cap, most), b)
    == trailer_line(after ++ b, b <> line, Nat.add(String.length(b), fuel),
      cap, most) : Step.Stand}
  & {Http.Cut{before, after ++ b}
    == Http.divide(Spec.wire.join(b <> line), "\r\n") : Http.Cut}
  & {False{} == Http.chunks.trailer(after ++ b) : Bool}

# --- what is never passed by ---

# LAW: a line that would have 65536 octets is read
law line_long:
  for +pat: String
  for +end: String
  for +size: Nat
  for +fuel: Nat
  for +line: List<&2, String>
  for +cap: Nat
  for +most: Nat
  for +b: String
  for +octets: Nat
  for big: {False{} == Nat.is_lt(Nat.add(String.length(b), size), 65536n)
    : Bool}
  {Step.step.stand.quiet(Step.Unline{pat, end, size, fuel, line, cap, most}, b,
      octets) == False{} : Bool}

# LAW: and so is a request over its limit
law line_large:
  for +pat: String
  for +end: String
  for +size: Nat
  for +fuel: Nat
  for +line: List<&2, String>
  for +cap: Nat
  for +most: Nat
  for +b: String
  for +octets: Nat
  for over: {True{} == Step.step.large(cap, octets) : Bool}
  {Step.step.stand.quiet(Step.Unline{pat, end, size, fuel, line, cap, most}, b,
      octets) == False{} : Bool}
