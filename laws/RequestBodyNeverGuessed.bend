# For every request whose Content-Length values agree and whose last transfer
# coding is not chunked (laws/ChunkedOnlyWhenLastCoding.bend), the server
# never guesses where the body ends (RFC 9112 §6.3): a request that sends
# neither Content-Length nor Transfer-Encoding has no body, whatever arrived
# after its head (item 7), so a second request sent on its heels is not taken
# for one but is the next (laws/RequestsTakenInTurn.bend); a Content-Length that does not read as a number
# (laws/DecimalsReadUpTo13Digits.bend) makes the request bad (item 5); and so
# does a last transfer coding other than chunked (item 4). In every other case
# the Content-Length frames the body
# (laws/RequestEqualContentLengthsFrameOneBody.bend). Nor is a framing field
# missed for how it is written: a request with a header line that has a space
# or a tab before its first colon is bad (§5.1), and no other line is taken
# for one. An HTTP/1.0 request that sends a Transfer-Encoding is bad, whatever
# its value, Content-Length or not (§6.1): HTTP/1.0 has no such field, so
# whatever passed the request on may have framed it by the rest. A request
# whose Transfer-Encoding fields have more than one coding, `gzip, chunked` or
# `chunked, chunked`, is bad too: the server takes off chunks and nothing else,
# so the handler would be given a body that is still coded (§6.1).
#
# also rests on: laws/RequestLinesNotMisread.bend (what is said here of a
# head's lines holds of the request)
import Base
import ../src/http.bend as Http
import ./defs/CharacterAbsent.bend as D1
import ./defs/HeadRefused.bend as R

# LAW (RFC 9112 §6.3 item 7): a request with neither framing field has an
# empty body
law ask_unframed:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for body: String
  {Http.ask.frame(method, target, hs, Http.NoCoding{}, [], body)
    == Http.Request{method, target, hs, ""} : Http.Request}

# LAW (RFC 9112 §6.3 item 5): a Content-Length that is not a number is a bad
# request
law ask_unread:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for +lens: List<&2, String>
  for body: String
  for ea: {True{} == Http.clen.agree(lens) : Bool}
  for er: {Http.BadLength{} == Http.clen.read(lens) : Http.Length}
  {Http.ask.frame(method, target, hs, Http.NoCoding{}, lens, body)
    == Http.Bad{"Content-Length is not a number of at most 13 digits"}
    : Http.Request}

# LAW (RFC 9112 §6.3 item 4): a last transfer coding that is not chunked is
# a bad request, Content-Length or not
law ask_coded:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for +lens: List<&2, String>
  for body: String
  for ea: {True{} == Http.clen.agree(lens) : Bool}
  {Http.ask.frame(method, target, hs, Http.OtherCoding{}, lens, body)
    == Http.Bad{"Transfer-Encoding is not chunked"} : Http.Request}

# LAW (RFC 9112 §5.1): a request with whitespace between a header name and
# its colon is bad
law fault_spaced:
  for +start: String
  for +ls: List<&2, String>
  for e: {True{} == Http.head.spaced(ls) : Bool}
  {Http.head.fault.lines(start <> ls)
    == Some{"a header name has whitespace before its colon"}
    : Maybe<&2, String>}

# LAW (RFC 9112 §6.1): an HTTP/1.0 request with a Transfer-Encoding is bad
law fault_coded_old:
  for +start: String
  for +ls: List<&2, String>
  for +v: String
  for +more: List<&2, String>
  for ev: {"HTTP/1.0" == Http.version.of(start) : String}
  for et: {v <> more == Http.head.values(ls, "transfer-encoding")
    : List<&2, String>}
  {R.refused(Http.head.fault.lines(start <> ls)) == True{} : Bool}

# LAW (RFC 9112 §6.1): a request with a coding beside chunked is bad
law fault_coded_twice:
  for +start: String
  for +ls: List<&2, String>
  for e: {Nat.is_lt(1n, Http.coding.count(Http.head.values(ls,
    "transfer-encoding"))) == True{} : Bool}
  {R.refused(Http.head.fault.lines(start <> ls)) == True{} : Bool}

# LAW (RFC 9110 §5.6.1): the codings of a list are those on each side of a
# comma
law count_comma:
  for +a: String
  for +b: String
  {Http.coding.count([a ++ SCon{',', b}])
    == Nat.add(Http.coding.count([a]), Http.coding.count([b])) : Nat}

# LAW (RFC 9110 §5.3): and those of each field
law count_fields:
  for +vs: List<&2, String>
  for +ws: List<&2, String>
  {Http.coding.count(List.append(&2, String, vs, ws))
    == Nat.add(Http.coding.count(vs), Http.coding.count(ws)) : Nat}

# LAW (RFC 9110 §5.6.1.2): a text with no comma is one, unless it is blank
law count_one:
  for +a: String
  for +e: {True{} == D1.avoids(a, ',') : Bool}
  {Http.coding.count([a])
    == Bool.pick(Nat, String.is_empty(Http.blanks.trim(a)), 0n, 1n) : Nat}

# LAW (RFC 9112 §5.1): a space or tab before a line's first colon is found,
# whichever line it is on
law spaced_found:
  for before: List<&2, String>
  for +name: String
  for +c: Char
  for +value: String
  for +after: List<&2, String>
  for +en: {True{} == D1.avoids(name, ':') : Bool}
  for +ec: {True{} == Bool.or(Char.is_eq(c, ' '), Char.is_eq(c, '\t'))
    : Bool}
  {Http.head.spaced(List.append(&2, String, before,
    (name ++ SCon{c, SCon{':', value}}) <> after)) == True{} : Bool}

# LAW (RFC 9112 §5.1): a line whose first colon comes right after its name is
# not taken for one
law spaced_only:
  for name: String
  for +c: Char
  for +value: String
  for +sp: Bool
  for +en: {True{} == D1.avoids(name, ':') : Bool}
  for +ek: {False{} == Char.is_eq(c, ':') : Bool}
  for +ec: {False{} == Bool.or(Char.is_eq(c, ' '), Char.is_eq(c, '\t'))
    : Bool}
  {Http.name.spaced(name ++ SCon{c, SCon{':', value}}, sp) == False{} : Bool}
