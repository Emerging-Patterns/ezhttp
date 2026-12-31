# What a client sends after a request is only handed on: it has no say in what
# the server reads of the request, or in whether the connection goes on. So
# for a request with no body, one whose head gives its length, or a chunked
# one read off its octets, src/server.bend reads the request with nothing left
# and keeps the octets after it as they arrived, not as text: requests sent
# one after another cost no more the more of them wait.
#
# That the text of the octets kept is the text that would have been left, and
# that the next request starts with them, is trusted (src/server.bend).
#
# also rests on: laws/RequestsTakenInTurn.bend (what is left),
# laws/HeldRequestIsTheRequest.bend (the request held)
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/held.bend as Held
import ../src/step.bend as Step
import ./defs/Onward.bend as D

# LAW: of a head with nothing to wait for, whatever follows it
law alone:
  for h: Held.Head
  for +after: String
  for e: {Held.Alone{} == Held.held.ahead.of(h) : Held.Ahead}
  {Held.held.alone.of(h, after)
    == D.heard(Held.held.alone.of(h, ""), after) : Step.Heard}

# LAW: of a body of the length its head gives
law sized:
  for w: Held.Want
  for body: Bytes.Bytes
  for +left: String
  {Held.held.whole(w, body, left)
    == D.held(Held.held.whole(w, body, ""), left) : Held.Held}

# LAW: of a chunked body, whether or not what follows it may be taken as what
# is next
law chunked:
  for w: Held.Want
  for body: Bytes.Bytes
  for +keep: Bool
  for +left: String
  {Held.held.chunked.whole(w, body, Held.held.chunk.left(keep, left))
    == D.held(Held.held.chunked.whole(w, body,
      Held.held.chunk.left(keep, "")), left) : Held.Held}
