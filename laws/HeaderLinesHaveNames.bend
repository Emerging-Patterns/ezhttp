# For every request, a header line that is not a name, a colon right after it
# and a value makes the request bad, `400`, and no other header line does. A name
# is a token, one or more letters, digits and the marks a token may hold (RFC
# 9110 §5.1, §5.6.2). So whitespace before the colon is refused (RFC 9112 §5.1),
# and so are a line with no colon, one with nothing before it, and a name with a
# control character, a bracket or a letter outside ASCII. Such a line names no
# field here, and whatever passed the request on may have read one in it.
#
# also rests on: laws/RequestLinesNotMisread.bend (what is said here of a
# head's lines holds of the request)
import Base
import ../src/http.bend as Http
import ../src/safe.bend as Safe
import ./defs/CharacterAbsent.bend as Absent

# LAW: a request with such a line is bad, for that reason
law unnamed_refused:
  for +start: String
  for +ls: List<&2, String>
  for e: {Http.head.unnamed(ls) == True{} : Bool}
  {Http.head.fault.lines(start <> ls)
    == Some{"a header line is not a name, a colon and a value"}
    : Maybe<&2, String>}

# LAW: it is found, whichever line it is
law unnamed_found:
  for before: List<&2, String>
  for +line: String
  for +after: List<&2, String>
  for +e: {Http.line.named(line) == False{} : Bool}
  {Http.head.unnamed(List.append(&2, String, before, line <> after)) == True{}
    : Bool}

# LAW: and any other is passed over
law named_passed:
  for +line: String
  for +ls: List<&2, String>
  for e: {Http.line.named(line) == True{} : Bool}
  {Http.head.unnamed(line <> ls) == Http.head.unnamed(ls) : Bool}

# LAW (RFC 9112 §5): a token, a colon and anything is a name and its value
law token_named:
  for +name: String
  for +value: String
  for +e: {Safe.token(name) == True{} : Bool}
  {Http.line.named(name ++ SCon{':', value}) == True{} : Bool}

# LAW (RFC 9110 §5.6.2): with a character that is in no token before the first
# colon, a line has no name
law char_unnamed:
  for +before: String
  for +cp: U32
  for +after: String
  for +e: {Absent.avoids(before, ':') == True{} : Bool}
  for +ec: {Safe.tchar(cp) == False{} : Bool}
  for +ek: {Char.is_eq(Chr{cp}, ':') == False{} : Bool}
  {Http.line.named(before ++ SCon{Chr{cp}, after}) == False{} : Bool}

# LAW: nor has one with nothing before it
law empty_unnamed:
  for +value: String
  {Http.line.named(SCon{':', value}) == False{} : Bool}

# LAW: nor one with no colon
law bare_unnamed:
  for +line: String
  for +e: {Absent.avoids(line, ':') == True{} : Bool}
  {Http.line.named(line) == False{} : Bool}
