# what the laws of a held request say it is
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../../src/http.bend as Http
import ../../src/step.bend as Step
import ../../src/held.bend as Held

# a request with this body
def with(req: Http.Request, body: String) -> Http.Request:
  match req:
    case Http.Bad{why}:
      Http.Bad{why}
    case Http.Request{method, target, headers, _body}:
      Http.Request{method, target, headers, body}

# what is held as step.bend has it: the request's body in it, one character
# for each octet
def heard(held: Held.Held) -> Step.Heard:
  match held:
    case Held.Held{req, body, after, old, _line}:
      Step.Asked{with(req, Bytes.to_string(body)), after}
    case Held.Told{heard, old, _seen, _line}:
      heard
