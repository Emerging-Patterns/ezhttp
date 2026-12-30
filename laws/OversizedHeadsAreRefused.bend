# For every text the server has received of a request: its head, the request
# line and the header fields up to and with the blank line, takes at most
# 65536 octets, and so does each line of a chunked body's framing, a chunk's
# size line or the last chunk with its trailer section. A request with more is
# refused with 431 (RFC 6585 §5) and nothing else is done with it: a head that
# ends past the limit, whatever follows, and a head or a line that has not
# ended once 65536 octets of it are there. A head that has not ended with
# fewer octets is waited for. A request within the limit is read as if there
# were none (laws/RequestReadUntilWhole.bend, laws/RequestsTakenInTurn.bend),
# so a text of under 65536 octets is.
#
# The server stops receiving as soon as the head has had its limit without its
# end, or a line of the framing has, and sends no `100 Continue` for a request
# it refuses. After the refusal it reads on and throws the octets away until
# the client closes, nothing arrives for 1000 ms, or 5000 ms have gone by, so
# that a client still sending can read the reply.
#
# also rests on: laws/RequestReadUntilWhole.bend (where a request stands)
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step

# --- the head ---

# LAW: a head that has not ended is refused once 65536 octets are there, and
# only then
law head_open:
  for +raw: String
  for e: {Http.NoCut{} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  {Step.step.refusal(raw)
    == Step.step.refuse.when(Http.octs.has(raw, 65536n)) : Maybe<&2, U32>}

# LAW: one whose blank line ends past 65536 octets is refused, whatever
# follows
law head_long:
  for +raw: String
  for +before: String
  for +after: String
  for e: {Http.Cut{before, after} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for long: {Nat.is_lt(65532n, String.length(before)) == True{} : Bool}
  {Step.step.refusal(raw) == Some{431} : Maybe<&2, U32>}

# LAW: one that ends within the limit is judged by what its head frames, and
# only a chunked body can have it refused for a line
law head_fits:
  for +raw: String
  for +before: String
  for +after: String
  for e: {Http.Cut{before, after} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for fits: {Nat.is_lt(65532n, String.length(before)) == False{} : Bool}
  {Step.step.refusal(raw)
    == Step.step.over.body(Step.step.frame.lined(Http.head.open(before),
      String.lines(Http.head.open(before))), after) : Maybe<&2, U32>}

# LAW: a body of a given length, or none, refuses no request
law unframed_fits:
  for +after: String
  for +n: Nat
  {Step.step.over.body(Http.Bare{}, after) == None{} : Maybe<&2, U32>}
  & {Step.step.over.body(Http.Sized{n}, after) == None{} : Maybe<&2, U32>}

# LAW: a chunked one does exactly when a line of its framing is too long
law chunked_lines:
  for +after: String
  {Step.step.over.body(Http.Chunked{}, after)
    == Step.step.refuse.when(
      Step.step.lines.long(String.length(after), after)) : Maybe<&2, U32>}

# --- the lines of a chunked body's framing (RFC 9112 §7.1) ---

# LAW: a size line that has not ended is too long once 65536 octets of it are
# there
law line_open:
  for +f: Nat
  for +rest: String
  for e: {Http.NoCut{} == Http.divide(rest, "\r\n") : Http.Cut}
  {Step.step.lines.long(1n+f, rest) == Http.octs.has(rest, 65536n) : Bool}

# LAW: so is one that ends past them, its CRLF counted
law line_long:
  for +f: Nat
  for +rest: String
  for +before: String
  for +after: String
  for e: {Http.Cut{before, after} == Http.divide(rest, "\r\n") : Http.Cut}
  for long: {Nat.is_lt(65534n, String.length(before)) == True{} : Bool}
  {Step.step.lines.long(1n+f, rest) == True{} : Bool}

# LAW: the last chunk's trailer section is too long once it and the size line
# take more than 65536 octets: `head` is what the size line took
law trailer_long:
  for +head: Nat
  for +rest: String
  for +before: String
  for +after: String
  {Step.step.lines.trailer(head, rest, Http.Cut{before, after})
    == Nat.is_lt(65536n, Nat.add(head, Nat.add(String.length(before), 4n)))
    : Bool}
  & {Step.step.lines.trailer(head, rest, Http.NoCut{})
    == Http.octs.has(rest, 65536n) : Bool}

# --- what is answered, and read ---

# LAW: a request that is refused is answered so, and is not read further
law refused_answered:
  for +raw: String
  for +octets: Nat
  for +status: U32
  for big: {Nat.is_lt(octets, 65536n) == False{} : Bool}
  for e: {Some{status} == Step.step.refusal(raw) : Maybe<&2, U32>}
  {Step.step.asked.within(raw, octets)
    == Step.Refused{Step.step.refuse.reply(status)} : Step.Heard}

# LAW: its reply has this status
law refused_reply:
  for +status: U32
  {Step.step.refuse.reply(status)
    == Http.Reply{status, [], "the request head is over 65536 octets"}
    : Http.Reply}

# LAW: a request that is not refused is read as before
law within_read:
  for +raw: String
  for +octets: Nat
  for e: {None{} == Step.step.refusal(raw) : Maybe<&2, U32>}
  {Step.step.asked.within(raw, octets) == Step.step.asked(raw) : Step.Heard}

# LAW: and so is every text of under 65536 octets, without being judged
law small_read:
  for +raw: String
  for +octets: Nat
  for small: {Nat.is_lt(octets, 65536n) == True{} : Bool}
  {Step.step.asked.within(raw, octets) == Step.step.asked(raw) : Step.Heard}

# --- when the server stops receiving ---

# LAW: a head that has not ended after 65536 octets stops it
law open_stops:
  for +raw: String
  for +before: Step.Wait
  for +text: String
  for +head: String
  for +octets: Nat
  for big: {Nat.is_lt(octets, 65536n) == False{} : Bool}
  {Step.step.gate.more(Step.Heading{}, before, text, Step.Head{head}, octets)
    == Step.Shut{431} : Step.Gate}

# LAW: with fewer octets it is waited for
law open_waits:
  for +before: Step.Wait
  for +text: String
  for +head: String
  for +octets: Nat
  for small: {Nat.is_lt(octets, 65536n) == True{} : Bool}
  {Step.step.gate.more(Step.Heading{}, before, text, Step.Head{head}, octets)
    == Step.Heading{} : Step.Gate}

# LAW: a head that ends is judged by all of the request there is
law ended_judged:
  for +raw: String
  for +text: String
  for +h: Http.Hear
  for +octets: Nat
  for big: {Nat.is_lt(octets, 65536n) == False{} : Bool}
  {Step.step.gate.more(Step.Heading{}, Step.Head{raw}, text, Step.Body{h},
      octets)
    == Step.step.gate.judged(Step.step.refusal(raw ++ text)) : Step.Gate}

# LAW: refused stops it, and not refused lets it go on
law judged:
  for +status: U32
  {Step.step.gate.judged(Some{status}) == Step.Shut{status} : Step.Gate}
  & {Step.step.gate.judged(None{}) == Step.Open{} : Step.Gate}

# LAW: a line of the framing that has not ended after 65536 octets stops it
law line_stops:
  for +before: Step.Wait
  for +text: String
  for +fuel: Nat
  for +rest: String
  for +octets: Nat
  for long: {Http.octs.has(rest, 65536n) == True{} : Bool}
  {Step.step.gate.more(Step.Open{}, before, text,
      Step.Body{Http.Walking{Http.Hold{fuel, rest}}}, octets)
    == Step.Shut{431} : Step.Gate}

# LAW: once refused, it stays refused
law shut_stays:
  for +before: Step.Wait
  for +text: String
  for +w: Step.Wait
  for +status: U32
  for +octets: Nat
  {Step.step.gate.more(Step.Shut{status}, before, text, w, octets)
    == Step.Shut{status} : Step.Gate}

# LAW: the server stops when the request is all there or refused, and not
# before
law stops:
  for +w: Step.Wait
  for +g: Step.Gate
  {Step.step.read.done(Step.Reading{w, g})
    == Bool.or(Step.step.wait.done(w), Step.step.gate.shut(g)) : Bool}

# LAW: where the request stands is what it was without a limit
# (laws/RequestReadUntilWhole.bend)
law waits_same:
  for +w: Step.Wait
  for +g: Step.Gate
  for +text: String
  for +octets: Nat
  {Step.step.read.wait(Step.step.read.more(Step.Reading{w, g}, text, octets))
    == Step.step.wait.more(w, text) : Step.Wait}

# LAW: no `100 Continue` is sent for a refused request
law refused_no_continue:
  for +w: Step.Wait
  for +status: U32
  for +asks: Bool
  {Step.step.continues(Step.Reading{w, Step.Shut{status}}, asks) == False{}
    : Bool}

# --- reading a refused request out ---

# LAW: each receive waits at most 1000 ms, and none goes past 5000 ms
law linger_ms:
  for +spent: Nat
  {Step.step.linger.ms(spent) == Nat.min(1000n, Nat.sub(5000n, spent)) : Nat}
