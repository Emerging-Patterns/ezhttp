# A reply to HEAD says in `Content-Length` how long the body it leaves out is,
# as the GET's head would (RFC 9110 §9.3.2: the same header fields). It says
# none where there is none to say: a body of no octets, which is also what a
# handler that builds none for a HEAD gives; a reply whose own fields name its
# length or its coding, which then stand alone; a 204 or a 304; and a streamed
# reply, whose length nobody knows (laws/StreamedRepliesAreChunked.bend). No
# octet of body follows (laws/BareRepliesWriteHeadOnly.bend), and the reply to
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
  for f: {False{} == Next.next.says(hs) : Bool}
  {Step.step.bare.head(on, Step.Counted{}, status, hs, n)
    == Http.respond.head.for(on, False{}, status, hs, n) : String}

# LAW: and for a text reply that body is the text's octets
law text_counted:
  for on: Bool
  for status: U32
  for hs: List<&2, Http.Header>
  for body: String
  {Step.step.text.sent(on, Step.Counted{}, status, hs, body)
    == Step.step.bare.head(on, Step.Counted{}, status, hs, Http.utf8.len(body))
    : String}

# LAW: a body of no octets is not counted
law empty_uncounted:
  for hs: List<&2, Http.Header>
  {Step.step.uncounted(0n, hs) == True{} : Bool}

# LAW: nor a reply that names its own length or coding
law own_length_stands:
  for +n: Nat
  for hs: List<&2, Http.Header>
  for f: {True{} == Next.next.says(hs) : Bool}
  {Step.step.uncounted(n, hs) == True{} : Bool}

# LAW: what is not counted is left out of the head
law uncounted_left_out:
  for on: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +n: Nat
  for e: {True{} == Step.step.uncounted(n, hs) : Bool}
  {Step.step.bare.head(on, Step.Counted{}, status, hs, n)
    == Http.respond.head.with(on, status, hs, n, True{}, "") : String}

# LAW: a 204 or a 304 says no length, as before
law other_bare:
  for +on: Bool
  for +status: U32
  for hs: List<&2, Http.Header>
  for n: Nat
  {Step.step.bare.head(on, Step.Bare{}, status, hs, n)
    == Http.respond.head.for(on, True{}, status, hs, 0n) : String}

# LAW: a text reply that is not bare is written as it was
law unbare_as_before:
  for on: Bool
  for +status: U32
  for hs: List<&2, Http.Header>
  for +body: String
  {Step.step.text.sent(on, Step.Whole{}, status, hs, body)
    == Http.respond.for(on, False{}, status, hs, body) : String}

# LAW: a reply of the server's own to any other method is written as it was
law own_as_before:
  for +method: String
  for +e: {False{} == String.eq(method, "HEAD") : Bool}
  for reply: Http.Reply
  {Step.step.answer.sent(method, reply) == Http.respond.of(reply) : String}
