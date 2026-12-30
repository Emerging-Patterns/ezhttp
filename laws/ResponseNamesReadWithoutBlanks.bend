# In a response, spaces and tabs between a field's name and its colon are not
# part of the name: `Content-Length : 5` is a Content-Length, and
# `Transfer-Encoding : chunked` a Transfer-Encoding. RFC 9112 §5.1 has a
# proxy remove them before it forwards a response, so a client reads the same
# response with a proxy before it and without one, instead of taking the
# chunk sizes for part of the body. Every line but the status line is read
# so, one by one, and a line with no such blanks is left as it is. A request
# with such a line is refused instead (laws/RequestBodyNeverGuessed.bend).
import Base
import ../src/http.bend as Http
import ./defs/CharacterAbsent.bend as D1
import ./defs/LastCoding.bend as D
import ./defs/SpacedNames.bend as Spaced

# LAW (RFC 9112 §5.1): blanks before a line's first colon are dropped, after
# any name that has none of them in it
law name_tight:
  for +name: String
  for +pad: String
  for +value: String
  for +en: {True{} == D.item(name) : Bool}
  for +ec: {True{} == D1.avoids(name, ':') : Bool}
  for +ep: {True{} == D.blanks(pad) : Bool}
  {Http.name.tight(name ++ (pad ++ SCon{':', value}), "")
    == name ++ SCon{':', value} : String}

# LAW: a line with no blank before its first colon, or with no colon, is left
# as it is
law name_kept:
  for line: String
  for +e: {False{} == Spaced.name.spaced(line, False{}) : Bool}
  {Http.name.tight(line, "") == line : String}

# LAW (RFC 9112 §4): the status line is left as it is, blanks and colons in
# its reason-phrase included
law status_line:
  for before: String
  for +start: String
  for +ls: List<&2, String>
  for e: {start <> ls == String.lines(before) : List<&2, String>}
  {Http.head.lines(before) == start <> Http.lines.tight(ls)
    : List<&2, String>}

# LAW: every line after it is read so, whichever it is
law each_line:
  for a: List<&2, String>
  for +h: String
  for +b: List<&2, String>
  {Http.lines.tight(List.append(&2, String, a, h <> b))
    == List.append(&2, String, Http.lines.tight(a),
      Http.name.tight(h, "") <> Http.lines.tight(b)) : List<&2, String>}
