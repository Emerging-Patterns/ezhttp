# The first line of a head, a request line or a status line, is never a header
# field, whatever it holds. A request line with a `:` in its method, `Host:evil
# /p HTTP/1.1`, is no `Host`, a `GET /x?at=12:30` adds no field, and nothing
# read of a head's fields (the list a handler or a caller gets, the body's
# length and coding, `Connection`) reads the first line. Every field is read of
# the lines after it.
#
# Whether a response's connection is kept is read of the whole head, but only of
# one whose first line starts `HTTP/1.1 ` (laws/KeptOnlyWhenReadExactly.bend),
# which names no field.
#
# also rests on: laws/RequestLinesNotMisread.bend (a request's fields are the
# lines after its first), laws/ContinueIsSentWhenAsked.bend (`Expect`),
# laws/RequestNamesItsHost.bend (`Host`)
import Base
import ../src/http.bend as Http
import ../src/held.bend as Held
import ../src/step.bend as Step
import ../src/next.bend as Next

# LAW (RFC 9112 §2.1): the body of a request is framed by the lines after the
# first
law framed_after:
  for start: String
  for +ls: List<&2, String>
  {Step.step.frame.head(None{}, start <> ls)
    == Step.step.frame(Http.head.coding(ls),
      Http.head.values(ls, "content-length")) : Http.Frame}

# LAW: what the client asks of the connection is read of them, and the first
# line gives the version alone
law connection_after:
  for before: String
  for +start: String
  for +ls: List<&2, String>
  for left: Unit -> Maybe<&2, String>
  {Next.next.lined.by(before, start <> ls, left)
    == Next.next.when(
      Bool.and(Next.next.asked(Http.version.of(start),
        Http.head.values(ls, "connection")), Next.next.clear(before)),
      String.eq(Http.version.of(start), "HTTP/1.0"), left) : Next.Next}

# LAW: a response's fields, and its framing, are read of the lines after its
# status line
law parsed_after:
  for +start: String
  for +ls: List<&2, String>
  for body: String
  {Http.parse.head(start <> ls, body)
    == Http.parse.status(Http.status.of(start <> ls), ls, body) : Http.Reply}

# LAW: as much for a client that knows its request's method
law final_after:
  for +asked: Bool
  for +start: String
  for +ls: List<&2, String>
  {Http.head.final(asked, start <> ls)
    == Http.head.final.of(
      Bool.or(asked, Http.status.empty(Http.status.of(start <> ls))),
      Http.status.of(start <> ls), ls) : Http.Plan}
