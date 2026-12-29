# proofs of laws/GetRequestLine.bend
import Base
import ../src/http.bend as Http
import ../laws/GetRequestLine.bend as Laws
import ./lemmas/BaseEqualities.bend as M1

def Laws.get_req_names_path(host, path, hs):
  M1.eq.starts_append(path,
    " HTTP/1.1\r\n" ++ Http.headers.lines(Http.request.fields("GET", host, hs, ""))
      ++ "\r\n")
