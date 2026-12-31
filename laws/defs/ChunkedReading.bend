# what the server makes of a chunked body it has walked: the state the machine
# stopped in, the data it kept and how far it walked, judged as server.bend
# judges them (held.chunk.see, held.chunk.final), and what is held for that
# verdict
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../../src/step.bend as Step
import ../../src/held.bend as Held
import ../../src/chunkline.bend as Line
import ./HeldRequests.bend as D

# a head's text, without a blank line before it, and what the server makes of
# it
def head(+before: String) -> Held.Head:
  +ls = String.lines(before)
  Held.Head{before, ls, Http.head.fault.of(before, ls)}

# the request of a head with a body of these octets
def request(
  before: String,
  +ls: List<&2, String>,
  data: String,
  left: Maybe<&2, String>
) -> Step.Heard:
  +req = Held.held.head(ls)
  Step.Asked{D.with(req, data),
    Held.held.chunked.next(Step.step.bad(req), before, ls, left)}

# what a verdict is heard as, `rest` being what follows the body and `n` the
# octets of the request received
def heard(
  v: Held.Verdict,
  +before: String,
  ls: List<&2, String>,
  data: String,
  rest: String,
  unmarked: Bool,
  n: Nat
) -> Step.Heard:
  match v:
    case Held.Whole{clean}:
      request(before, ls, data,
        Held.held.chunk.left(Bool.and(clean, unmarked), rest))
    case Held.Cut{}:
      request(before, ls, data, None{})
    case Held.Torn{tail}:
      Step.step.asked.within(0n, before ++ "\r\n\r\n" ++ tail, n)
    case Held.Refuse{status}:
      Step.Refused{Step.step.refuse.reply(status)}
    case Held.More{}:
      Step.Over{}

# the verdict on a body of `total` octets of which `walked` were walked, the
# machine standing at `s`
def verdict(
  +most: Nat,
  +s: Line.Scan,
  walked: Nat,
  +total: Nat
) -> Held.Verdict:
  +large = Step.step.large(most, total)
  Held.held.chunk.final(
    Held.held.chunk.see(Step.step.large(most, walked), s, large, total), s,
    large, total)

# the reading of a body after a head, all of it walked from the start
def reading(most: Nat, +before: String, +body: String, n: Nat) -> Step.Heard:
  +start = Line.scan.start()
  +walked = Line.scan.walked(body, start)
  heard(verdict(most, Line.scan.text(body, start), walked,
    String.length(body)), before, String.lines(before),
    Line.scan.data(body, start), String.drop(body, walked),
    Line.scan.unmarked(body, start), n)
