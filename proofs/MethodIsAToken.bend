# proofs of laws/MethodIsAToken.bend
import Base
import ../src/http.bend as Http
import ../src/safe.bend as Safe
import ../laws/MethodIsAToken.bend as Laws
import ../laws/RequestLineIsThreeWords.bend as Line
import ./lemmas/ChunksSettled.bend as Settled
import ./RequestLineIsThreeWords.bend as _Three

# what a method is asked is what a token is
law is_token:
  for +m: String
  {Http.method.ok(m)
    == Bool.and(Bool.not(String.is_empty(m)), Safe.tchars(m)) : Bool}

def is_token(m):
  match m:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

# words whose first is no token are no request line
law no_words:
  for ws: List<&2, String>
  for e: {Bool.and(Bool.not(String.is_empty(Http.first(ws))),
    Safe.tchars(Http.first(ws))) == False{} : Bool}
  {Http.line.words(ws) == False{} : Bool}

def no_words(ws, e):
  match ws:
    case Con{+m, Con{_t, Con{+v, Nil{}}}}:
      +no = Equal.trans(Bool, Http.method.ok(m),
        Bool.and(Bool.not(String.is_empty(m)), Safe.tchars(m)), False{},
        is_token(m), e)
      %Equal.sym(Bool, Http.method.ok(m), False{}, no) :
        {Bool.and(Http.version.ok(Http.first(String.split(v, '\r'))), _)
          == False{} : Bool}
      Settled.and_false(Http.version.ok(Http.first(String.split(v, '\r'))))
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, _}}}}:
      {==}

def Laws.method_refused(start, ls, e):
  Line.line_refused(start, ls, no_words(String.split(start, ' '), e))
