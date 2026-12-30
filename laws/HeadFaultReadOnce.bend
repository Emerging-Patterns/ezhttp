# A server asks once what a head is refused for, and both readings that need
# the answer take it from there: what comes after the head
# (laws/HeldRequestIsTheRequest.bend), and, when there is nothing to wait for,
# the request itself. Each is what the reading that asks for itself says, for
# every text and every list of lines, whatever they hold.
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/held.bend as Held

# LAW: what comes after a head is the same with the fault asked beforehand
law ahead_once:
  for +before: String
  for +ls: List<&2, String>
  {Held.held.ahead.of(Held.Head{before, ls, Http.head.fault.of(before, ls)})
    == Held.held.ahead(before, ls) : Held.Ahead}

# LAW: the request of a head with nothing after it to wait for is the same
law asked_once:
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  {Held.held.alone.of(Held.Head{before, ls, Http.head.fault.of(before, ls)},
      after)
    == Step.step.asked.of(Http.ask.lined(before, ls, after), before, ls, after)
    : Step.Heard}
