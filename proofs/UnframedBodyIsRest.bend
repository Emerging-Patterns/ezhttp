# proofs of laws/UnframedBodyIsRest.bend
import Base
import ../src/http.bend as Http
import ../laws/UnframedBodyIsRest.bend as Laws
import ../laws/HeadPlannedBeforeBody.bend as Head
import ./HeadPlannedBeforeBody.bend as PHead

def Laws.unframed_is_rest(n, ls, body, e1, e2):
  Equal.cong(Http.Plan, Http.Reply, p => Http.plan.text(p, body),
    Http.head.plan(Some{n}, ls),
    Http.Planned{n, Http.head.list(ls), Http.Closed{}},
    Head.plan_closed(n, ls, e1, e2))
