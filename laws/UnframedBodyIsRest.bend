# For every response head that names a status, sends no Content-Length and no
# chunked Transfer-Encoding, and for every text after it, `parse_response`
# reads that whole text as the body: it runs to the close of the connection
# (RFC 9112 §6.3 item 8).
#
# also rests on: laws/HeadPlannedBeforeBody.bend
import Base
import ../src/http.bend as Http

# LAW (RFC 9112 §6.3): with neither framing header the rest of the connection
# is the body (Connection: close)
law unframed_is_rest:
  for +n: U32
  for +ls: List<&2, String>
  for +body: String
  for e1: {[] == Http.head.values(ls, "content-length") : List<&2, String>}
  for e2: {False{} == String.contains(String.to_lower(Http.head.go(ls,
    "transfer-encoding")), "chunked") : Bool}
  {Http.parse.status(Some{n}, ls, body)
    == Http.Reply{n, Http.head.list(ls), body} : Http.Reply}
