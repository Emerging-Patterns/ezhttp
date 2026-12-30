# proofs of laws/ResponseNeedsStatus.bend
import Base
import ../src/http.bend as Http
import ../laws/ResponseNeedsStatus.bend as Laws

def Laws.parse_needs_status(ls, body, e):
  %e : {Http.parse.status(_, Http.head.rest(ls), body)
    == Http.Torn{"the response has no status line"}
    : Http.Reply}
  {==}
