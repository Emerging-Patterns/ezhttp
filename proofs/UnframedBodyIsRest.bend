# proofs of laws/UnframedBodyIsRest.bend
import Base
import ../src/http.bend as Http
import ../laws/UnframedBodyIsRest.bend as Laws
import ../laws/HeadPlannedBeforeBody.bend as Head
import ../laws/defs/LastCoding.bend as Coding
import ./HeadPlannedBeforeBody.bend as PHead
import ./lemmas/BaseEqualities.bend as M1

law plan_rest:
  for +n: U32
  for +ls: List<&2, String>
  for +e1: {[] == Http.head.values(ls, "content-length") : List<&2, String>}
  for te: Http.Coding
  for et: {te == Http.head.coding(ls) : Http.Coding}
  for e2: {False{} == Coding.by_chunks(te) : Bool}
  {Http.head.plan(Some{n}, ls)
    == Http.Planned{n, Http.head.list(ls), Http.Closed{}} : Http.Plan}

def plan_rest(n, ls, e1, te, et, e2):
  match te:
    case Http.NoCoding{}:
      Head.plan_closed(n, ls, e1, et)
    case Http.ByChunks{}:
      M1.eq.bit.absurd(&2, {Http.head.plan(Some{n}, ls)
        == Http.Planned{n, Http.head.list(ls), Http.Closed{}} : Http.Plan}, e2)
    case Http.OtherCoding{}:
      Head.plan_other(n, ls, e1, et)

def Laws.unframed_is_rest(n, ls, body, e1, te, et, e2):
  Equal.cong(Http.Plan, Http.Reply, p => Http.plan.text(p, body),
    Http.head.plan(Some{n}, ls),
    Http.Planned{n, Http.head.list(ls), Http.Closed{}},
    plan_rest(n, ls, e1, te, et, e2))
