# ezhttp/src/expect: whether a client that asked to hear `100 Continue` before
# it sends a request's body is to be sent it (RFC 9110 §10.1.1). server.bend
# acts on these answers, with one send and nothing else.
import Base
import ./safe.bend as Safe
import ./http.bend as Http
import ./next.bend as Next
import ./step.bend as Step
import ./held.bend as Held

# the interim response, whole: it has no fields and no body
def expect.reply() -> String:
  "HTTP/1.1 100 Continue\r\n\r\n"

# whether a head's lines ask for it. An HTTP/1.0 client doesn't know a 1xx, so
# its Expect is passed over.
def expect.asked(ls: List<&2, String>) -> Bool:
  match ls:
    case []:
      False{}
    case start <> +t:
      Safe.all.step(String.eq(Http.version.of(start), "HTTP/1.1"),
        _u => Next.next.option(Http.head.values(t, "expect"), "100-continue"))

# whether a body is still to come after a head, and nothing of it is there. A
# head that is refused waits for none: its 400 is the answer.
def expect.open(before: String, ls: List<&2, String>, +after: String) -> Bool:
  Safe.all.step(String.is_empty(after),
    _u => Bool.not(Step.step.settled(
      Http.hear.body(Step.step.frame.lined(before, ls), after))))

# whether it is to be sent once a head has arrived, with `after` after it
def expect.head(
  before: String,
  +ls: List<&2, String>,
  after: String
) -> Bool:
  Safe.all.step(expect.open(before, ls, after), _u => expect.asked(ls))

def expect.cut(c: Http.Cut) -> Bool:
  match c:
    case Http.NoCut{}:
      False{}
    case Http.Cut{+before, after}:
      expect.head(before, String.lines(before), after)

# the same, of a request that stands at `w` when the text `b` arrives: once its
# head had ended, that was seen to
def expect.text(w: Step.Wait, b: String) -> Bool:
  match w:
    case Step.Head{raw}:
      expect.cut(Http.ask.open(Http.divide(raw ++ b, "\r\n\r\n")))
    case Step.Body{_h}:
      False{}

# the same, of a request whose body stays in its octets, `have` of which have
# arrived, head and all
def expect.held(w: Held.Want, have: Nat) -> Bool:
  Held.Want{before, ls, at, _size} = w
  Safe.all.step(Nat.is_eq(have, U32.to_nat(at)),
    _u => expect.head(before, ls, ""))
