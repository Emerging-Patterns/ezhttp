# For every request, a method that is not a token (RFC 9110 §9.1, §5.6.2; RFC
# 9112 §3), one or more letters, digits and the marks a token may hold, makes
# the request bad, `400`, and the handler is not called. So `Host:x`, `G(T`, a
# method with a control character in it and an empty one are refused.
import Base
import ../src/http.bend as Http
import ../src/safe.bend as Safe
import ./defs/HeadRefused.bend as R

# LAW (RFC 9112 §3): a head whose method is no token, not one or more token
# characters, is refused
law method_refused:
  for +start: String
  for +ls: List<&2, String>
  for e: {Bool.and(
    Bool.not(String.is_empty(Http.first(String.split(start, ' ')))),
    Safe.tchars(Http.first(String.split(start, ' ')))) == False{} : Bool}
  {R.refused(Http.head.fault.lines(start <> ls)) == True{} : Bool}
