# For every request whose Content-Length values agree and that is not
# chunked, the server never guesses where the body ends (RFC 9112 §6.3): a
# request that sends neither Content-Length nor Transfer-Encoding has no
# body, whatever arrived after its head (item 7), so a second request sent on
# its heels is not taken for one; a Content-Length that does not read as a
# number (laws/DecimalsReadUpTo13Digits.bend) makes the request bad (item 5);
# and so does a Transfer-Encoding other than chunked (item 4). In every other
# case the Content-Length frames the body
# (laws/RequestEqualContentLengthsFrameOneBody.bend). Nor is a framing field
# missed for how it is written: a request with a header line that has a space
# or a tab before its first colon is bad (§5.1), and no other line is taken
# for one.
import Base
import ../src/http.bend as Http
import ./defs/CharacterAbsent.bend as D1

# LAW (RFC 9112 §6.3 item 7): a request with neither framing field has an
# empty body
law ask_unframed:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for body: String
  {Http.ask.frame(method, target, hs, "", [], body)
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
  {Http.ask.frame(method, target, hs, "", lens, body)
    == Http.Bad{"Content-Length is not a number of at most 13 digits"}
    : Http.Request}

# LAW (RFC 9112 §6.3 item 4): a Transfer-Encoding that is not chunked is a
# bad request, Content-Length or not
law ask_coded:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for +te: String
  for +lens: List<&2, String>
  for body: String
  for ea: {True{} == Http.clen.agree(lens) : Bool}
  for ec: {False{} == String.contains(String.to_lower(te), "chunked") : Bool}
  for en: {False{} == String.is_empty(te) : Bool}
  {Http.ask.frame(method, target, hs, te, lens, body)
    == Http.Bad{"Transfer-Encoding is not chunked"} : Http.Request}

# LAW (RFC 9112 §5.1): a request with whitespace between a header name and
# its colon is bad
law ask_spaced:
  for +start: String
  for +ls: List<&2, String>
  for body: String
  for e: {True{} == Http.head.spaced(ls) : Bool}
  {Http.ask.head(start <> ls, body)
    == Http.Bad{"a header name has whitespace before its colon"}
    : Http.Request}

# LAW (RFC 9112 §5.1): any other request is read by its lines
law ask_unspaced:
  for +start: String
  for +ls: List<&2, String>
  for +body: String
  for e: {False{} == Http.head.spaced(ls) : Bool}
  {Http.ask.head(start <> ls, body)
    == Http.ask.parts(String.split(start, ' '), start <> ls, body)
    : Http.Request}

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
