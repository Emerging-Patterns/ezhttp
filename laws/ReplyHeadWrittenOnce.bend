# A server writes the head of a text reply without copying a field's
# characters more than once, and without copying a field that needs no change.
# What it writes is what respond.for says (laws/ReplyEndsWhereItSays.bend,
# laws/ReplyFieldsKeepTheirLine.bend), for every status, every field and every
# body.
import Base
import ../src/http.bend as Http

# LAW: the reply written is the reply
law reply:
  for +on: Bool
  for bare: Bool
  for +status: U32
  for headers: List<&2, Http.Header>
  for +body: String
  {Http.respond.for.quick(on, bare, status, headers, body)
    == Http.respond.for(on, bare, status, headers, body) : String}
