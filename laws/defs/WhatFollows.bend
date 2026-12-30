# the two halves of what the server heard: the request, and what comes after
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../../src/step.bend as Step

# the request heard; a connection with none has a bad one
def request(h: Step.Heard) -> Http.Request:
  match h:
    case Step.Asked{req, next}:
      req
    case Step.Failed{line}:
      Http.Bad{line}
    case Step.Late{reply}:
      Http.Bad{""}
    case Step.Refused{reply}:
      Http.Bad{""}
    case Step.Over{}:
      Http.Bad{""}

# what comes after it; nothing when there was none
def next(h: Step.Heard) -> Next.Next:
  match h:
    case Step.Asked{req, next}:
      next
    case Step.Failed{line}:
      Next.Ends{}
    case Step.Late{reply}:
      Next.Ends{}
    case Step.Refused{reply}:
      Next.Ends{}
    case Step.Over{}:
      Next.Ends{}
