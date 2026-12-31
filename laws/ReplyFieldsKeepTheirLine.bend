# A header field a handler gives, when it is written at all
# (laws/ReplyHasOneLength.bend), is written on one line of the reply,
# whatever its name and value hold: each CR, LF and NUL in either is written
# as a space, the replacement RFC 9110 §5.5 names, and every other character
# as it is. So text from a request that a handler puts in a field (a path in
# a `Location`, say) cannot end the field and start another, such as a
# `Set-Cookie`, or end the head and start a body. A field with none of the
# three is written exactly as given. This holds for a text reply, an octets
# reply and a streamed one, whose heads all write their fields this way
# (laws/ReplyHeadFramesBody.bend, laws/StreamedRepliesAreChunked.bend).
import Base
import ../src/http.bend as Http
import ../src/safe.bend as Safe

# LAW (RFC 9110 §5.5): a string holding a CR, an LF or a NUL anywhere is not
# a field value
law value_refuses_break:
  for +a: String
  for +cp: U32
  for +b: String
  for e: {Bool.or(U32.is_eq(cp, 13), Bool.or(U32.is_eq(cp, 10),
    U32.is_eq(cp, 0))) == True{} : Bool}
  {Safe.value(a ++ SCon{Chr{cp}, b}) == False{} : Bool}

# LAW: any other character leaves the verdict to the rest
law value_passes_other:
  for +cp: U32
  for +t: String
  for e: {Bool.or(U32.is_eq(cp, 13), Bool.or(U32.is_eq(cp, 10),
    U32.is_eq(cp, 0))) == False{} : Bool}
  {Safe.value(SCon{Chr{cp}, t}) == Safe.value(t) : Bool}

# LAW: no written name or value holds a CR, an LF or a NUL
law flat_has_no_break:
  for +s: String
  {Safe.value(Safe.flat(s)) == True{} : Bool}

# LAW: each CR, LF or NUL is written as one space, and what is around it as
# it would be without it
law flat_writes_space:
  for +a: String
  for +cp: U32
  for +b: String
  for e: {Bool.or(U32.is_eq(cp, 13), Bool.or(U32.is_eq(cp, 10),
    U32.is_eq(cp, 0))) == True{} : Bool}
  {Safe.flat(a ++ SCon{Chr{cp}, b})
    == Safe.flat(a) ++ " " ++ Safe.flat(b) : String}

# LAW: a string with none of the three is written as it is
law flat_keeps_value:
  for +s: String
  for +e: {Safe.value(s) == True{} : Bool}
  {Safe.flat(s) == s : String}

# LAW: a reply's fields are written in order, each as its flat name, `: `,
# its flat value and CRLF
law reply_field_line:
  for +name: String
  for +value: String
  for +t: List<&2, Http.Header>
  {Http.headers.lines(Http.headers.flat(Http.H{name, value} <> t))
    == (Safe.flat(name) ++ ": " ++ Safe.flat(value) ++ "\r\n")
      ++ Http.headers.lines(Http.headers.flat(t)) : String}
