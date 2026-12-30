# For every text the server has received and every request it reads from it
# after which the connection goes on (RFC 9112 §9.3), exactly that request's
# octets are taken: the text is a request `t` and then what is left, and
# whatever stands after `t` instead, the server reads the same request and
# that is what is left. So no octet of a body becomes part of the next
# request, none that came after a request is lost, and neither depends on how
# the octets are split over the server's receives: requests a client sends
# without waiting for their replies (§9.3.2) are read one by one, in order.
#
# What is left is what stands after the body the framing fields name (§6.3):
# after the head when there are none, after as many octets as the one
# Content-Length says, or after the last chunk and its blank line. A request
# that has not all arrived, or does not parse, leaves nothing: its connection
# ends with its reply.
#
# also rests on: laws/RequestReadUntilWhole.bend (when a request has all
# arrived), laws/UnclearRequestEndsConnection.bend (which requests do not go
# on for how they are written)
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ./defs/WhatFollows.bend as D

# LAW: the request the server reads is the one all of the text makes
law asked_request:
  for +raw: String
  {D.request(Step.step.asked(raw)) == Http.ask(raw) : Http.Request}

# LAW (RFC 9112 §6.3, §9.3.2): a request the connection goes on after is
# taken, and nothing else is
law taken:
  for +raw: String
  for +req: Http.Request
  for +old: Bool
  for +left: String
  for +e: {Step.Asked{req, Next.Goes{old, left}} == Step.step.asked(raw)
    : Step.Heard}
  exs t: String
  {t ++ left == raw : String} & (@z: String ->
    {Step.step.asked(t ++ z) == Step.Asked{req, Next.Goes{old, z}}
      : Step.Heard})

# LAW: a connection goes on only after a request that has all arrived
law goes_whole:
  for +raw: String
  for +req: Http.Request
  for +old: Bool
  for +left: String
  for +e: {Step.Asked{req, Next.Goes{old, left}} == Step.step.asked(raw)
    : Step.Heard}
  {Step.step.wait.done(Step.step.wait.of(raw)) == True{} : Bool}

# LAW: and never after one that does not parse
law bad_ends:
  for +raw: String
  for +why: String
  for e: {Http.Bad{why} == Http.ask(raw) : Http.Request}
  {D.next(Step.step.asked(raw)) == Next.Ends{} : Next.Next}

# --- where a body ends ---

# LAW (RFC 9112 §6.3 item 7): with no framing field all that comes after the
# head is left
law left_unframed:
  for most: Nat
  for after: String
  {Next.next.left([], [], most, after) == Some{after} : Maybe<&2, String>}

# LAW (RFC 9112 §6.3 item 6): with a Content-Length that says how long the
# body is, what comes after the body is
law left_sized:
  for +v: String
  for +most: Nat
  for +body: String
  for +rest: String
  for +e: {Http.Length{String.length(body)} == Http.clen.read([v])
    : Http.Length}
  {Next.next.left([], [v], most, body ++ rest) == Some{rest}
    : Maybe<&2, String>}

# LAW (RFC 9112 §6.3 item 4, §7): with a Transfer-Encoding of chunked, what
# comes after the chunks is, when there are at most so many
law left_coded:
  for +most: Nat
  for after: String
  {Next.next.left(["chunked"], [], most, after)
    == Next.next.chunks(most, after) : Maybe<&2, String>}

# LAW (RFC 9112 §7.1): a chunked body is read chunk by chunk, from the line
# that says how long the first is
law left_chunked:
  for +body: String
  for +f: Nat
  {Next.next.chunks(1n+f, body) == Next.next.sized(Http.divide(body, "\r\n"),
    s => Next.next.chunks(f, s)) : Maybe<&2, String>}

# LAW (RFC 9112 §7.1): after a chunk of as many octets as its size line says,
# and their CRLF, stands the next
law left_chunk:
  for +size: String
  for +n: Nat
  for +data: String
  for +after: String
  for -more: String -> Maybe<&2, String>
  for +ep: {True{} == Next.next.plain(size) : Bool}
  for +en: {1n+n == Http.hexlen(size) : Nat}
  for +ed: {1n+n == String.length(data) : Nat}
  {Next.next.sized(Http.Cut{size, data ++ ("\r\n" ++ after)}, more)
    == more(after) : Maybe<&2, String>}

# LAW (RFC 9112 §7.1): after the chunk of size 0 and a blank line, all that
# stands there is left
law left_last:
  for +size: String
  for +after: String
  for -more: String -> Maybe<&2, String>
  for +ep: {True{} == Next.next.plain(size) : Bool}
  for +en: {0n == Http.hexlen(size) : Nat}
  {Next.next.sized(Http.Cut{size, "\r\n" ++ after}, more)
    == Some{after} : Maybe<&2, String>}
