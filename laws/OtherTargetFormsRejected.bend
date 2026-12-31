# For every method, target, header lines and body, a request-target that does
# not start with `/`, is not `*` and is no `http` or `https` URI (a bare
# `relative` path, `ftp://host/a`, the `host:port` of a CONNECT) is of no form
# that is taken, and the request is bad (RFC 9112 §3.2).
import Base
import ../src/http.bend as Http

# LAW (RFC 9112 §3.2): a target of none of the three forms taken is rejected
law ask_rejects_other_forms:
  for +method: String
  for +target: String
  for +ls: List<&2, String>
  for body: String
  for es: {False{} == String.starts_with(target, "/") : Bool}
  for ea: {False{} == String.eq(target, "*") : Bool}
  for eh: {None{} == Http.target.after("http://", target)
    : Maybe<&2, String>}
  for et: {None{} == Http.target.after("https://", target)
    : Maybe<&2, String>}
  {Http.ask.line(method, target, ls, body)
    == Http.Bad{"the request-target is not in origin-form"} : Http.Request}
