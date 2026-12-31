# A reply the server writes says at most once how long it is, and says it
# itself. Two Content-Length fields that differ make a message invalid (RFC
# 9110 §8.6, RFC 9112 §6.3), and a proxy and a client that pick differently cut
# the stream in different places. So of a handler's fields none that is named
# Content-Length or Transfer-Encoding, in any letters, is written: not beside
# the body the server writes and counts, nor on a streamed reply, which is
# framed by the server alone. Every other field is written, in order.
#
# A head with no body to count may say a length the handler knows: the reply
# to a HEAD whose handler built no body, and a 304. It says it when the
# handler's Content-Length fields are all one plain number, and then once; a
# 204 says none.
#
# src/server.bend writes a reply's head with `step.text.sent.said`,
# `step.bare.head`, `step.octets.head.said` or `step.stream.sent`: trusted, as
# its sends are, and as is that it hands them what `next.says` said of the
# same fields. Refusals of the server's own have no such field
# (laws/OwnRepliesAdorned.bend).
#
# also rests on: laws/ReplyHeadFramesBody.bend (the head written for given
# fields), laws/HeadSaysTheLength.bend (which reply is written how)
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step

# --- which fields are left out ---

# LAW: no field that is written is named Content-Length or Transfer-Encoding,
# in any letters, with any blanks around it
law none_left:
  for hs: List<&2, Http.Header>
  {False{} == Next.next.says(Step.step.own(hs)) : Bool}

# LAW: the server asks `next.says` once a reply and hands the answer to what
# writes the head (`step.text.sent.said`, `step.octets.head.said`): an answer
# of no leaves every field, as `step.own` would
law asked_once:
  for hs: List<&2, Http.Header>
  {Step.step.own.if(Next.next.says(hs), hs) == Step.step.own(hs)
    : List<&2, Http.Header>}

# LAW: every other field is written, before those after it
law others_kept:
  for +name: String
  for +value: String
  for +t: List<&2, Http.Header>
  for +e: {False{} == Next.next.lengthy(Http.blanks.skip(name)) : Bool}
  {Step.step.own(Http.H{name, value} <> t)
    == Http.H{name, value} <> Step.step.own(t) : List<&2, Http.Header>}

# LAW: and a field is another unless its name starts with one of the two
law other_names:
  for +name: String
  for c: {False{} == String.starts_with(
    String.to_lower(Http.blanks.skip(name)), "content-length") : Bool}
  for t: {False{} == String.starts_with(
    String.to_lower(Http.blanks.skip(name)), "transfer-encoding") : Bool}
  {Next.next.lengthy(Http.blanks.skip(name)) == False{} : Bool}

# --- the heads the server writes ---

# LAW: a streamed reply has the server's framing alone, whoever the client is:
# its head is laws/StreamedRepliesAreChunked.bend's for the fields that are
# written
law stream_own:
  for old: Bool
  for on: Bool
  for status: U32
  for hs: List<&2, Http.Header>
  {Step.step.stream.sent(old, on, status, hs)
    == Step.step.stream.head(old, on, status, Step.step.own(hs)) : String}

# LAW: an octets reply has the server's length alone
law octets_own:
  for on: Bool
  for status: U32
  for +hs: List<&2, Http.Header>
  for n: Nat
  {Step.step.octets.head(on, status, hs, n)
    == Http.respond.head.for(on, False{}, status, Step.step.own(hs), n)
    : String}

# --- a length the server can't count ---

# LAW: a HEAD with no body to count says the reply's own length, once
law head_uncounted:
  for +on: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  {Step.step.bare.head(on, Step.Counted{}, status, hs, 0n)
    == Http.respond.head.with(on, status,
      List.append(&2, Http.Header, Step.step.own(hs), Step.step.stated(hs)),
      0n, True{}, "") : String}

# LAW: and so does a 304
law not_modified:
  for +on: Bool
  for +hs: List<&2, Http.Header>
  for n: Nat
  {Step.step.bare.head(on, Step.Bare{}, 304, hs, n)
    == Http.respond.head.with(on, 304,
      List.append(&2, Http.Header, Step.step.own(hs), Step.step.stated(hs)),
      0n, True{}, "") : String}

# LAW: a 204 says none
law no_content:
  for +on: Bool
  for +hs: List<&2, Http.Header>
  for n: Nat
  {Step.step.bare.head(on, Step.Bare{}, 204, hs, n)
    == Http.respond.head.for(on, True{}, 204, Step.step.own(hs), 0n)
    : String}

# LAW: what a reply says is at most one field
law stated_once:
  for values: List<&2, String>
  {Nat.is_le(List.length(&2, Http.Header, Step.step.stated.of(values)), 1n)
    == True{} : Bool}

# LAW: one plain number is said as it is
law stated_number:
  for +value: String
  for a: {False{} == String.is_empty(Http.blanks.trim(value)) : Bool}
  for d: {True{} == Step.step.digits(Http.blanks.trim(value)) : Bool}
  {Step.step.stated.of([value])
    == [Http.H{"Content-Length", Http.blanks.trim(value)}]
    : List<&2, Http.Header>}

# LAW: what is no number is not
law stated_junk:
  for +value: String
  for t: List<&2, String>
  for d: {False{} == Step.step.digits(Http.blanks.trim(value)) : Bool}
  {Step.step.stated.of(value <> t) == [] : List<&2, Http.Header>}

# LAW (RFC 9112 §6.3): nor are two that differ
law stated_differ:
  for +first: String
  for +second: String
  for t: List<&2, String>
  for e: {False{} == String.eq(Http.blanks.trim(second),
    Http.blanks.trim(first)) : Bool}
  {Step.step.stated.of(first <> second <> t) == [] : List<&2, Http.Header>}
