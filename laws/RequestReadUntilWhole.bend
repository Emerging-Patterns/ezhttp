# For every request, however its octets are split over the server's receives,
# the request the handler gets is the one all of its octets make. The server
# keeps where the request stands (`step.wait.of` of the text so far). For all
# texts `a` and `b` that state advanced by `b` is the state for `a ++ b`; once
# it says nothing more is needed (`step.wait.done`), no text after `a` changes
# how `a` is read, the request and its body alike or the reason it is bad;
# and while it asks for more, `a` is not a request yet: it reads as bad, or it
# is a chunked one whose trailer section has not ended (RFC 9112 §7.1.2). So
# the server neither answers a request that is still arriving nor waits for
# more than its head frames: the chunks up to the last one, the octets its
# Content-Length names, or nothing.
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ./defs/RequestsArriving.bend as Arr

# LAW: the state for a text, advanced by more text, is the state for the two
# together
law wait_more:
  for +a: String
  for +b: String
  {Step.step.wait.more(Step.step.wait.of(a), b) == Step.step.wait.of(a ++ b)
    : Step.Wait}

# LAW (RFC 9112 §6.3): once nothing more is needed, no more text changes how
# the request is read
law wait_final:
  for +a: String
  for +b: String
  for +e: {True{} == Step.step.wait.done(Step.step.wait.of(a)) : Bool}
  {Http.ask(a ++ b) == Http.ask(a) : Http.Request}

# LAW (RFC 9112 §6.3): while more is needed, the text is not a whole request
law wait_open:
  for +a: String
  for +e: {False{} == Step.step.wait.done(Step.step.wait.of(a)) : Bool}
  {Bool.or(Arr.bad(Http.ask(a)), Arr.trailing(a)) == True{} : Bool}
