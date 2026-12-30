# proofs of laws/ContinuationLineRejected.bend
import Base
import ../src/http.bend as Http
import ../laws/ContinuationLineRejected.bend as Laws
import ./lemmas/ColonCut.bend as Colon

def Laws.head_line_rejects_continuation(_h, e):
  %Equal.sym(Http.Cut, Http.colon.cut(_h), Http.divide(_h, ":"),
    Colon.cut(_h)) :
    {Http.head.from_cut(_) == None{} : Maybe<&2, Http.Header>}
  %e : {Http.head.from_cut(_) == None{} : Maybe<&2, Http.Header>}
  {==}
