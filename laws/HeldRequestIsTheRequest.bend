# A request whose head gives the length of its body is the same request with
# its body kept in the octets it came in. For every head and every body of the
# length it gives (`held.ahead`), whatever comes after the body, what the
# server holds (`held.whole`) is what all of the text reads as
# (`step.asked.cut`, laws/RequestsTakenInTurn.bend): the same method, target,
# fields and body, or the same reason it is bad, and the same octets left for
# the next request, or none. The server stops receiving at the same octet
# (laws/RequestReadUntilWhole.bend). A head with nothing to wait for after it
# is whole as it stands.
#
# also rests on: laws/OneOctetPerChar.bend (a character of a received text is
# an octet)
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/held.bend as Held
import ../src/qs.bend as Qs
import ./defs/HeldRequests.bend as D

# LAW (RFC 9112 §6.3 item 6): the request held is the request
law held_request:
  for +before: String
  for at: U32
  for +size: Nat
  for body: Bytes.Bytes
  for +left: String
  for +e: {Held.Measured{size} == Held.held.ahead(before, String.lines(before))
    : Held.Ahead}
  for +e_size: {String.length(Bytes.to_string(body)) == size : Nat}
  {D.heard(Held.held.whole(Held.Want{before, String.lines(before), at, size},
      body, left))
    == Step.step.asked.cut(Http.Cut{before, Bytes.to_string(body) ++ left})
    : Step.Heard}

# LAW: its body is there when so many octets are after the head, whatever
# stands before the body
law held_there:
  for raw: String
  for +before: String
  for +after: String
  for +at: U32
  for +size: Nat
  for +e: {Held.Measured{size} == Held.held.ahead(before, String.lines(before))
    : Held.Ahead}
  {Held.held.there(Held.Want{before, String.lines(before), at, size},
      Nat.add(U32.to_nat(at), Http.octs.len(after)))
    == Step.step.wait.done(Step.step.wait.at(raw, Http.Cut{before, after}))
    : Bool}

# LAW: after a head with nothing to wait for, nothing is waited for
law held_alone:
  for raw: String
  for +before: String
  for +after: String
  for e: {Held.Alone{} == Held.held.ahead(before, String.lines(before))
    : Held.Ahead}
  {Step.step.wait.done(Step.step.wait.at(raw, Http.Cut{before, after}))
    == True{} : Bool}

# LAW: a request read as text is handed on the same way: its body taken out
# of it, and decoded beside it (laws/HandlerGetsRequestText.bend)
law held_apart:
  for +req: Http.Request
  {Step.step.text(req) == D.with(Step.step.text(Held.held.bare(req)),
    Qs.octets.text(Step.step.octets(req))) : Http.Request}
