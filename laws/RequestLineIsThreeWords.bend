# For every request, a request line that is not a method, a target and an
# HTTP/1 version, one space between them (RFC 9112 §3), is refused, `400`, and
# the handler is not called. So a target with a space in it is not cut at the
# space, with what comes after it read as the version, which another reader of
# the same line may do otherwise; a line with no version, as HTTP/0.9 had it,
# is no request; and neither is one that names a version whose messages may
# mean something else (RFC 9110 §2.5), such as HTTP/2.0. The version is
# `HTTP/1.` and one digit, in capitals (RFC 9112 §2.3).
#
# also rests on: laws/RequestLinesNotMisread.bend (what is said here of a
# head's lines holds of the request)
import Base
import ../src/http.bend as Http
import ./defs/CharacterAbsent.bend as Absent
import ./defs/HeadRefused.bend as R

# LAW (RFC 9112 §3): a head whose first line is not such a line is refused
law line_refused:
  for +start: String
  for +ls: List<&2, String>
  for e: {Http.line.ok(start) == False{} : Bool}
  {R.refused(Http.head.fault.lines(start <> ls)) == True{} : Bool}

# --- its words ---

# LAW: three words are such a line when the third is a version and the first a
# method, a token (laws/MethodIsAToken.bend)
law line_three:
  for +method: String
  for +target: String
  for +version: String
  for +em: {True{} == Absent.avoids(method, ' ') : Bool}
  for +et: {True{} == Absent.avoids(target, ' ') : Bool}
  for +ev: {True{} == Absent.avoids(version, ' ') : Bool}
  {Http.line.ok(method ++ SCon{' ', target ++ SCon{' ', version}})
    == Bool.and(Http.version.ok(Http.first(String.split(version, '\r'))),
      Http.method.ok(method)) : Bool}

# LAW: a line with three spaces or more is none, wherever they are
law line_more:
  for +a: String
  for +b: String
  for +c: String
  for +d: String
  {Http.line.ok(a ++ SCon{' ', b ++ SCon{' ', c ++ SCon{' ', d}}}) == False{}
    : Bool}

# LAW: nor is one with a single space
law line_two:
  for +a: String
  for +b: String
  for +ea: {True{} == Absent.avoids(a, ' ') : Bool}
  for +eb: {True{} == Absent.avoids(b, ' ') : Bool}
  {Http.line.ok(a ++ SCon{' ', b}) == False{} : Bool}

# LAW: nor one with none
law line_one:
  for +a: String
  for +ea: {True{} == Absent.avoids(a, ' ') : Bool}
  {Http.line.ok(a) == False{} : Bool}

# --- its version ---

# LAW (RFC 9112 §2.3): after `HTTP/1.` comes one digit
law version_digit:
  for +c: Char
  {Http.version.ok("HTTP/1." ++ SCon{c, ""}) == Char.is_digit(c) : Bool}

# LAW: and nothing more
law version_long:
  for +c: Char
  for +d: Char
  for +t: String
  {Http.version.ok("HTTP/1." ++ SCon{c, SCon{d, t}}) == False{} : Bool}

# LAW: a text that starts otherwise is no version
law version_other:
  for +v: String
  for e: {String.starts_with(v, "HTTP/1.") == False{} : Bool}
  {Http.version.ok(v) == False{} : Bool}
