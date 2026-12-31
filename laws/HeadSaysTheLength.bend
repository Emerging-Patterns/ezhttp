# A reply to HEAD says in `Content-Length` how long the body it leaves out is,
# as the GET's head would (RFC 9110 §9.3.2: the same header fields). It says
# none where there is none to say: a body of no octets, which is also what a
# handler that builds none for a HEAD gives, unless it says one itself; a 204;
# and a streamed reply, whose length nobody knows
# (laws/StreamedRepliesAreChunked.bend). Which of a reply's own fields are
# written is laws/ReplyHasOneLength.bend's. No octet of body follows
# (laws/BareRepliesWriteHeadOnly.bend), and the reply to
# any other method is written as it was.
#
# src/server.bend takes a reply's shape from `step.shape` and writes a text
# reply as `step.text.sent`, a bare octets reply as `step.bare.head` of its
# length, and a reply of its own as `step.answer.sent`: trusted, as its sends
# are.
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step

# LAW: the shape that writes no body is the reply `step.bare` says is bare
# (laws/BareRepliesWriteHeadOnly.bend)
law shape_bare:
  for method: String
  for status: U32
  {Step.step.shape.bare(Step.step.shape(method, status))
    == Step.step.bare(method, status) : Bool}

# LAW: a reply to HEAD that would have a body is counted
law head_counted:
  for status: U32
  for e: {False{} == Http.status.nocontent(status) : Bool}
  {Step.step.shape("HEAD", status) == Step.Counted{} : Step.Shape}

# LAW: a reply to any other method that has a body is written whole
law other_whole:
  for method: String
  for status: U32
  for e: {False{} == String.eq(method, "HEAD") : Bool}
  for n: {False{} == Http.status.nocontent(status) : Bool}
  {Step.step.shape(method, status) == Step.Whole{} : Step.Shape}

# LAW (RFC 9110 §15.3.5, §15.4.5): a 204 or a 304 is never counted
law nocontent_bare:
  for method: String
  for status: U32
  for n: {True{} == Http.status.nocontent(status) : Bool}
  {Step.step.shape(method, status) == Step.Bare{} : Step.Shape}

# LAW: the head of a counted reply is the one the GET's body would go under
law head_is_gets:
  for +on: Bool
  for status: U32
  for +hs: List<&2, Http.Header>
  for +n: Nat
  for +e: {False{} == Nat.is_eq(n, 0n) : Bool}
  {Step.step.bare.head(on, Step.Counted{}, status, hs, n)
    == Step.step.octets.head(on, status, hs, n) : String}

# LAW: and for a text reply that body is the text's octets
law text_counted:
  for on: Bool
  for status: U32
  for hs: List<&2, Http.Header>
  for body: String
  {Step.step.text.sent(on, Step.Counted{}, status, hs, body)
    == Step.step.bare.head(on, Step.Counted{}, status, hs, Http.utf8.len(body))
    : String}

# LAW: a text reply that is not bare is written as it was, with the fields that
# are the handler's to give
law unbare_as_before:
  for on: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  {Step.step.text.sent(on, Step.Whole{}, status, hs, body)
    == Http.respond.for(on, False{}, status, Step.step.own(hs), body) : String}

# LAW: a reply of the server's own to any other method is written as it was,
# when it has no field that says its length
law own_as_before:
  for +method: String
  for +e: {False{} == String.eq(method, "HEAD") : Bool}
  for +status: U32
  for +hs: List<&2, Http.Header>
  for body: String
  for +k: {hs == Step.step.own(hs) : List<&2, Http.Header>}
  for +s: {[] == Step.step.stated(hs) : List<&2, Http.Header>}
  {Step.step.answer.sent(method, Http.Reply{status, hs, body})
    == Http.respond.of(Http.Reply{status, hs, body}) : String}

# LAW: and a torn one
law torn_as_before:
  for +method: String
  for +e: {False{} == String.eq(method, "HEAD") : Bool}
  for why: String
  {Step.step.answer.sent(method, Http.Torn{why})
    == Http.respond.of(Http.Torn{why}) : String}
