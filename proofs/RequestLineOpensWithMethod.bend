# proofs of laws/RequestLineOpensWithMethod.bend
import Base
import ../src/http.bend as Http
import ../laws/RequestLineOpensWithMethod.bend as Laws
import ./lemmas/BaseEqualities.bend as M1

def Laws.request_names_method(method, host, path, hs, body):
  M1.eq.starts_append(method,
    " " ++ path ++ " HTTP/1.1\r\n"
      ++ Http.headers.lines(Http.request.fields(method, host, hs, body))
      ++ "\r\n" ++ body)
