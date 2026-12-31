# what the laws of what follows a request are stated with
import Base
import ../../src/next.bend as Next
import ../../src/step.bend as Step
import ../../src/held.bend as Held

# what comes after a request, with this text left where there is any
def next(n: Next.Next, left: String) -> Next.Next:
  match n:
    case Next.Ends{}:
      Next.Ends{}
    case Next.Goes{old, _none}:
      Next.Goes{old, left}

# the same of what was heard
def heard(h: Step.Heard, left: String) -> Step.Heard:
  match h:
    case Step.Asked{req, after}:
      Step.Asked{req, next(after, left)}
    case other:
      other

# the same of what is held
def held(h: Held.Held, left: String) -> Held.Held:
  match h:
    case Held.Held{req, body, after, old, line}:
      Held.Held{req, body, next(after, left), old, line}
    case Held.Told{said, old, seen, line}:
      Held.Told{heard(said, left), old, seen, line}
