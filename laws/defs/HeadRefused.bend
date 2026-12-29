# whether a request is refused for its head, whatever the reason
import Base

# whether there is a reason
def refused(m: Maybe<&2, String>) -> Bool:
  match m:
    case Some{why}:
      True{}
    case None{}:
      False{}
