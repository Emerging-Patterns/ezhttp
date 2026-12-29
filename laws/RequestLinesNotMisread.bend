# For every request, a head that another reader of the same octets could take
# apart otherwise is refused, `400`, and the handler is not called
# (laws/BadRequestAnswers400.bend). Such a head holds a CR that no LF comes
# after (RFC 9112 §2.2: a line's end to some readers, and text to others) or a
# NUL (RFC 9110 §5.5), or it has a line that starts with a space or a tab: such
# a line goes on the field before it (`obs-fold`, RFC 9112 §5.2), or comes
# before the first field (§2.2). A head with none of these is read as its lines,
# each of which ends at its LF.
#
# also rests on: laws/RequestNamesItsHost.bend and
# laws/RequestBodyNeverGuessed.bend, which say what else a head is refused for
import Base
import ../src/http.bend as Http
import ./defs/CharacterAbsent.bend as Absent
import ./defs/HeadRefused.bend as R

# --- what is refused ---

# LAW (RFC 9112 §2.2): a CR followed by anything but an LF
law stray_cr:
  for +a: String
  for +c: Char
  for +b: String
  for e: {False{} == Char.is_eq(c, '\n') : Bool}
  {R.refused(Http.head.fault(a ++ SCon{'\r', SCon{c, b}})) == True{} : Bool}

# LAW (RFC 9112 §2.2): a CR the head ends with, as the CR of the blank line
# comes after it
law stray_cr_end:
  for +a: String
  {R.refused(Http.head.fault(a ++ "\r")) == True{} : Bool}

# LAW (RFC 9110 §5.5): a NUL
law stray_nul:
  for +a: String
  for +b: String
  {R.refused(Http.head.fault(a ++ SCon{Chr{0}, b})) == True{} : Bool}

# LAW (RFC 9112 §2.2, §5.2): a line after the request line that starts with a
# space or a tab
law line_blank:
  for +a: String
  for +c: Char
  for +b: String
  for e: {True{} == Bool.or(Char.is_eq(c, ' '), Char.is_eq(c, '\t')) : Bool}
  {R.refused(Http.head.fault(a ++ SCon{'\n', SCon{c, b}})) == True{} : Bool}

# --- and what is not ---

# LAW: a text with no CR and no NUL is passed over, with the CR LF after it
law stray_line:
  for line: String
  for +rest: String
  for +er: {True{} == Absent.avoids(line, '\r') : Bool}
  for +en: {True{} == Absent.avoids(line, Chr{0}) : Bool}
  {Http.head.stray(line ++ "\r\n" ++ rest, False{})
    == Http.head.stray(rest, False{}) : Bool}

# LAW: and at the end of the head
law stray_last:
  for line: String
  for +er: {True{} == Absent.avoids(line, '\r') : Bool}
  for +en: {True{} == Absent.avoids(line, Chr{0}) : Bool}
  {Http.head.stray(line, False{}) == False{} : Bool}

# LAW: past a line's first character, what comes next is judged where the next
# line starts
law folded_line:
  for line: String
  for +rest: String
  for +e: {True{} == Absent.avoids(line, '\n') : Bool}
  {Http.head.folded(line ++ SCon{'\n', rest}, False{})
    == Http.head.folded(rest, True{}) : Bool}

# LAW: a line that starts with any other character is passed over
law folded_start:
  for +c: Char
  for +t: String
  for e: {False{} == Bool.or(Char.is_eq(c, ' '), Char.is_eq(c, '\t')) : Bool}
  {Http.head.folded(SCon{c, t}, True{}) == Http.head.folded(SCon{c, t}, False{})
    : Bool}

# LAW: and so is the last one
law folded_last:
  for line: String
  for +e: {True{} == Absent.avoids(line, '\n') : Bool}
  {Http.head.folded(line, False{}) == False{} : Bool}

# LAW: a head with none of these is judged by its lines
law fault_none:
  for +before: String
  for es: {False{} == Http.head.stray(before, False{}) : Bool}
  for ef: {False{} == Http.head.folded(before, False{}) : Bool}
  {Http.head.fault(before) == Http.head.fault.lines(String.lines(before))
    : Maybe<&2, String>}

# LAW: what a head is refused for by its lines, it is refused for
law fault_lines:
  for +before: String
  for +ls: List<&2, String>
  for el: {ls == String.lines(before) : List<&2, String>}
  for e: {R.refused(Http.head.fault.lines(ls)) == True{} : Bool}
  {R.refused(Http.head.fault(before)) == True{} : Bool}

# --- what becomes of the request ---

# LAW: a request that is refused for its head is bad, for that reason, whatever
# comes after its head
law fault_bad:
  for +before: String
  for body: String
  for why: String
  for e: {Some{why} == Http.head.fault(before) : Maybe<&2, String>}
  {Http.ask.cut(Http.Cut{before, body}) == Http.Bad{why} : Http.Request}

# LAW: any other is read by its lines, the first of them its request line
law fault_read:
  for +before: String
  for +body: String
  for +start: String
  for +ls: List<&2, String>
  for el: {start <> ls == String.lines(before) : List<&2, String>}
  for e: {None{} == Http.head.fault(before) : Maybe<&2, String>}
  {Http.ask.cut(Http.Cut{before, body})
    == Http.ask.parts(String.split(start, ' '), start <> ls, body)
    : Http.Request}
