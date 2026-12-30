# A client that sends `Expect: 100-continue` holds a request's body back until
# it hears that it may send it, or gives up waiting. The server sends such a
# client `100 Continue` when an HTTP/1.1 request's head has arrived, a body is
# to come after it and nothing of it has (RFC 9110 §10.1.1). It is sent to
# nobody else: not for a request that doesn't ask, nor to an HTTP/1.0 client,
# nor for a head that is refused or has no body to wait for, whose answer
# comes at once, nor when some of the body is there already. It is sent once
# for a request, however its octets are split over the receives.
#
# Whether the handler will take the body isn't asked first, and any other
# expectation is passed over, where RFC 9110 allows a 417.
#
# also rests on: laws/RequestReadUntilWhole.bend (what a request waits for)
import Base
import ../src/expect.bend as Expect
import ../src/held.bend as Held
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step

# LAW (RFC 9110 §10.1.1): a client that asks, and whose body is waited for, is
# sent it
law sent_asked:
  for +raw: String
  for +before: String
  for +start: String
  for +fields: List<&2, String>
  for waits: {Step.step.wait.done(Step.step.wait.at(raw, Http.Cut{before, ""}))
    == False{} : Bool}
  for lines: {String.lines(before) == start <> fields : List<&2, String>}
  for version: {String.eq(Http.version.of(start), "HTTP/1.1") == True{} : Bool}
  for asks: {Next.next.option(Http.head.values(fields, "expect"),
    "100-continue") == True{} : Bool}
  {Expect.expect.cut(Http.Cut{before, ""}) == True{} : Bool}

# LAW: a client that doesn't ask is not
law unasked:
  for +before: String
  for +start: String
  for +fields: List<&2, String>
  for +after: String
  for asks: {Next.next.option(Http.head.values(fields, "expect"),
    "100-continue") == False{} : Bool}
  {Expect.expect.head(before, start <> fields, after) == False{} : Bool}

# LAW (RFC 9110 §10.1.1): nor is one that doesn't speak HTTP/1.1
law old_unasked:
  for +before: String
  for +start: String
  for +fields: List<&2, String>
  for +after: String
  for version: {String.eq(Http.version.of(start), "HTTP/1.1") == False{} : Bool}
  {Expect.expect.head(before, start <> fields, after) == False{} : Bool}

# LAW: nor one whose request is waited for no longer: it is refused for its
# head, or has no body
law settled_unsent:
  for +raw: String
  for +before: String
  for +after: String
  for done: {Step.step.wait.done(Step.step.wait.at(raw, Http.Cut{before, after}))
    == True{} : Bool}
  {Expect.expect.cut(Http.Cut{before, after}) == False{} : Bool}

# LAW: nor one that has begun its body
law begun_unsent:
  for +before: String
  for +ls: List<&2, String>
  for +h: Char
  for +t: String
  {Expect.expect.head(before, ls, SCon{h, t}) == False{} : Bool}

# --- once, however the octets are split ---

# LAW: whether a text completes a head that asks is what all of the text says
law split_same:
  for +a: String
  for +b: String
  {Expect.expect.text(Step.Head{a}, b)
    == Expect.expect.cut(Http.ask.open(Http.divide(a ++ b,
      "\r\n\r\n"))) : Bool}

# LAW: once the head was there, it isn't sent again
law sent_once:
  for h: Http.Hear
  for b: String
  {Expect.expect.text(Step.Body{h}, b) == False{} : Bool}

# LAW: a request whose body stays in its octets is told of the same way when
# they end where its body starts
law held_same:
  for +before: String
  for +at: U32
  for +size: Nat
  {Expect.expect.held(Held.Want{before, String.lines(before), at, size},
      U32.to_nat(at))
    == Expect.expect.cut(Http.Cut{before, ""}) : Bool}

# LAW: and not at all when there are more
law held_begun:
  for +before: String
  for +ls: List<&2, String>
  for +at: U32
  for +size: Nat
  for +have: Nat
  for more: {Nat.is_eq(have, U32.to_nat(at)) == False{} : Bool}
  {Expect.expect.held(Held.Want{before, ls, at, size}, have) == False{} : Bool}

# --- what is sent ---

# LAW (RFC 9110 §15.2): it is an interim response, so the client reads what
# comes after it as the answer (laws/InterimResponsesSkipped.bend)
law reply_skipped:
  for +f: Nat
  for +head: Bool
  for +h: Char
  for +t: String
  {Http.parse.to.go(1n+f, head,
      Http.divide(Expect.expect.reply() ++ SCon{h, t}, "\r\n\r\n"))
    == Http.parse.to.go(f, head, Http.divide(SCon{h, t}, "\r\n\r\n"))
    : Http.Reply}
