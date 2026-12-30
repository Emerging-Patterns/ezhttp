# A client that closes its connection, or its sending side, before any octet of
# its first request has arrived asked for nothing: it is sent no reply and the
# connection is closed, with no line logged. One that closes after some of a
# request has arrived is answered for what there is, as before. So a client
# that only connects and goes is never told `400`, as one that stays silent is
# not (laws/ClientsGetBoundedTime.bend) and one that closes between two
# requests is not (laws/IdleConnectionIsClosed.bend).
import Base
import ../src/step.bend as Step

# LAW: nothing received is no request
law nothing_over:
  for +raw: String
  for e: {"" == raw : String}
  {Step.step.closed(raw) == Step.Over{} : Step.Heard}

# LAW: anything else is read as the request it is
law something_read:
  for +h: Char
  for +t: String
  {Step.step.closed(SCon{h, t}) == Step.step.asked(SCon{h, t}) : Step.Heard}
