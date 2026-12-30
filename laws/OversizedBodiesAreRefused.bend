# A serve may set the most octets a request's body has; without one (0, the
# default) a body of any size is taken. A request whose body takes more, as it
# is on the wire, is refused with 413 (RFC 9110 §15.5.14) and nothing else is
# done with it: at once when its Content-Length says more, so that no body is
# waited for and no `100 Continue` sent; and a chunked one once more octets
# than that have arrived after its head and it has not ended within them, its
# framing and trailers counted. A request within the limit is read as if there
# were none. With a line of the framing over 65536 octets too
# (laws/OversizedHeadsAreRefused.bend), the request is refused for one of the
# two. The server stops receiving as soon as more than the head and the limit
# has arrived of a request that is not all there, and reads out what the
# client still sends as after a 431.
#
# also rests on: laws/OversizedHeadsAreRefused.bend,
# laws/RequestReadUntilWhole.bend (when a chunked body has ended)
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step

# --- which sizes are too large ---

# LAW: with no limit no size is too large
law no_limit:
  for +n: Nat
  {Step.step.large(0n, n) == False{} : Bool}

# LAW: with one, exactly the sizes over it are
law over_limit:
  for +m: Nat
  for +n: Nat
  {Step.step.large(1n+m, n) == Nat.is_lt(1n+m, n) : Bool}

# LAW: a body of a given length is refused 413 exactly when that is too large
law sized_body:
  for +most: Nat
  for +n: Nat
  for +after: String
  {Step.step.over.body(most, Http.Sized{n}, after)
    == Step.step.refuse.large(Step.step.large(most, n)) : Maybe<&2, U32>}
  & {Step.step.refuse.large(True{}) == Some{413} : Maybe<&2, U32>}
  & {Step.step.refuse.large(False{}) == None{} : Maybe<&2, U32>}

# --- a chunked body ---

# LAW: it is refused 431 for a line within the limit that is too long, else 413
# when it is over the limit
law chunked_judged:
  for +m: Nat
  for +after: String
  {Step.step.over.body(1n+m, Http.Chunked{}, after)
    == Step.step.over.framing(
      Step.step.lines.long(String.length(Http.octs.take(after, 1n+m)),
        Http.octs.take(after, 1n+m)),
      Step.step.unended(1n+m, after, Http.octs.take(after, 1n+m)))
    : Maybe<&2, U32>}

# LAW: what the two make
law framing:
  for +unended: Bool
  {Step.step.over.framing(True{}, unended) == Some{431} : Maybe<&2, U32>}
  & {Step.step.over.framing(False{}, unended)
    == Step.step.refuse.large(unended) : Maybe<&2, U32>}

# LAW: one with no more octets than the limit after its head is not over it
law unended_fits:
  for +m: Nat
  for +after: String
  for +within: String
  for e: {False{} == Http.octs.has(after, 2n+m) : Bool}
  {Step.step.unended(1n+m, after, within) == False{} : Bool}

# LAW: one with more is, exactly when it has not ended within the limit
law unended_over:
  for +m: Nat
  for +after: String
  for +within: String
  for e: {True{} == Http.octs.has(after, 2n+m) : Bool}
  {Step.step.unended(1n+m, after, within)
    == Bool.not(Step.step.ended(within)) : Bool}

# --- what is answered ---

# LAW: the reply to a body over the limit is a 413 that says so
law refused_reply:
  for +status: U32
  for e: {True{} == U32.is_eq(status, 413) : Bool}
  {Step.step.refuse.reply(status)
    == Http.Reply{status, [], "the request body is over the server's limit"}
    : Http.Reply}

# LAW: with a limit every request is judged, however short
law judged:
  for +m: Nat
  for +raw: String
  for +octets: Nat
  {Step.step.asked.within(1n+m, raw, octets)
    == Step.step.asked.judged(Step.step.refusal(1n+m, raw), raw) : Step.Heard}

# --- when the server stops receiving ---

# LAW: once a head has ended, a request may take its octets and the limit's
law cap_of_head:
  for +m: Nat
  for +before: String
  for +after: String
  {Step.step.cap(1n+m, Http.Cut{before, after})
    == Nat.add(1n+m, Nat.add(String.length(before), 4n)) : Nat}

# LAW: a head that ends is judged, and its request given that many
law ended_judged:
  for +m: Nat
  for +raw: String
  for +text: String
  for +h: Http.Hear
  for +octets: Nat
  {Step.step.gate.more(1n+m, Step.Heading{}, Step.Head{raw}, text,
      Step.Body{h}, octets)
    == Step.step.gate.judged(Step.step.refusal(1n+m, raw ++ text),
      Step.step.cap(1n+m, Http.divide(raw ++ text, "\r\n\r\n"))) : Step.Gate}

# LAW: more octets than that of a request that is not all there stop it
law over_stops:
  for +most: Nat
  for +cap: Nat
  for +before: Step.Wait
  for +text: String
  for +w: Step.Wait
  for +octets: Nat
  for open: {Step.step.wait.done(w) == False{} : Bool}
  for big: {Step.step.large(cap, octets) == True{} : Bool}
  {Step.step.gate.more(most, Step.Open{cap}, before, text, w, octets)
    == Step.Shut{413} : Step.Gate}

# LAW: no more than that, and no line too long, lets it go on
law within_goes_on:
  for +most: Nat
  for +cap: Nat
  for +before: Step.Wait
  for +text: String
  for +w: Step.Wait
  for +octets: Nat
  for small: {Step.step.large(cap, octets) == False{} : Bool}
  for short: {Step.step.wait.long(w) == False{} : Bool}
  {Step.step.gate.more(most, Step.Open{cap}, before, text, w, octets)
    == Step.Open{cap} : Step.Gate}

# LAW: a request that is all there is left to be judged as a whole
law whole_judged:
  for +most: Nat
  for +cap: Nat
  for +before: Step.Wait
  for +text: String
  for +w: Step.Wait
  for +octets: Nat
  for all: {Step.step.wait.done(w) == True{} : Bool}
  {Step.step.gate.more(most, Step.Open{cap}, before, text, w, octets)
    == Step.Open{cap} : Step.Gate}

# LAW: the limit a request is read under is the one it started with
law limit_kept:
  for +w: Step.Wait
  for +g: Step.Gate
  for +most: Nat
  for +text: String
  for +octets: Nat
  {Step.step.read.most(Step.step.read.more(Step.Reading{w, g, most}, text,
      octets)) == most : Nat}

# --- the serve's limit ---

# LAW: a serve's forks take the limit it was given, and none without one
law pool_most:
  for +slots: Chan(Unit)
  for +max: U32
  for +done: Chan(Unit)
  for +tracked: Bool
  for +wait: U32
  for +open: Chan(Unit)
  for +most: U32
  {Step.step.pool.most(Step.step.pool.within(
      Step.step.pool(slots, max, done, tracked, wait, open), most))
    == U32.to_nat(most) : Nat}
  & {Step.step.pool.most(Step.step.pool(slots, max, done, tracked, wait, open))
    == 0n : Nat}

# LAW: a connection that no loop of ours accepted has none
law alone_most:
  for +open: Chan(Unit)
  for +wait: Nat
  {Step.step.pool.most(Step.step.pool.alone(open, wait)) == 0n : Nat}
