# proofs of laws/HeadSaysTheLength.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../laws/HeadSaysTheLength.bend as Laws
import ../laws/HeadAndNoContentHaveNoBody.bend as Shape
import ../laws/ReplyEndsWhereItSays.bend as Ends
import ../laws/ReplyHeadWrittenOnce.bend as Written
import ./HeadAndNoContentHaveNoBody.bend as ProvedShape
import ./ReplyEndsWhereItSays.bend as ProvedEnds
import ./ReplyHeadWrittenOnce.bend as Once
import ./lemmas/WalksOverAppendedText.bend as W

# the two questions a shape is made of, answered either way
law shaped_bare:
  for head: Bool
  for none: Bool
  {Step.step.shape.bare(Step.step.shape.of(head, none))
    == Bool.or(head, none) : Bool}

def shaped_bare(head, none):
  match head none:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# a status with no body is bare, whatever the method
law shaped_none:
  for head: Bool
  {Step.step.shape.of(head, True{}) == Step.Bare{} : Step.Shape}

def shaped_none(head):
  match head:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.shape_bare(method, status):
  shaped_bare(String.eq(method, "HEAD"), Http.status.nocontent(status))

def Laws.head_counted(status, e):
  %e : {Step.step.shape.of(True{}, _) == Step.Counted{} : Step.Shape}
  {==}

def Laws.other_whole(method, status, e, n):
  %e : {Step.step.shape.of(_, Http.status.nocontent(status))
    == Step.Whole{} : Step.Shape}
  %n : {Step.step.shape.of(False{}, _) == Step.Whole{} : Step.Shape}
  {==}

def Laws.nocontent_bare(method, status, n):
  %n : {Step.step.shape.of(String.eq(method, "HEAD"), _)
    == Step.Bare{} : Step.Shape}
  shaped_none(String.eq(method, "HEAD"))

# the head of a reply that is not bare, of some octets, says them
law said:
  for +on: Bool
  for +n: Nat
  for e: {False{} == Nat.is_eq(n, 0n) : Bool}
  {False{} == Http.respond.unsaid(on, False{}, n) : Bool}

def said(on, n, e):
  match on:
    case True{}:
      {==}
    case False{}:
      e

def Laws.head_is_gets(on, status, hs, n, e, f):
  %f : {Http.respond.head.with.quick(on, status, hs, n,
      Bool.or(Nat.is_eq(n, 0n), _), "")
    == Http.respond.head.for(on, False{}, status, hs, n) : String}
  %e : {Http.respond.head.with.quick(on, status, hs, n, Bool.or(_, False{}), "")
    == Http.respond.head.for(on, False{}, status, hs, n) : String}
  %said(on, n, e) : {Http.respond.head.with.quick(on, status, hs, n, False{},
      "")
    == Http.respond.head.with(on, status, hs, n, _, "") : String}
  Once.head(on, status, hs, n, False{}, "")

def Laws.text_counted(on, status, hs, body):
  {==}

def Laws.empty_uncounted(hs):
  {==}

def Laws.own_length_stands(n, hs, f):
  %f : {Bool.or(Nat.is_eq(n, 0n), _) == True{} : Bool}
  W.or_true(Nat.is_eq(n, 0n))

def Laws.uncounted_left_out(on, status, hs, n, e):
  %e : {Http.respond.head.with.quick(on, status, hs, n, _, "")
    == Http.respond.head.with(on, status, hs, n, True{}, "") : String}
  Once.head(on, status, hs, n, True{}, "")

def Laws.other_bare(on, status, hs, n):
  Once.head(on, status, hs, 0n, Http.respond.unsaid(on, True{}, 0n), "")

def Laws.unbare_as_before(on, status, hs, body):
  Written.reply(on, False{}, status, hs, body)

# to a method that is not HEAD a text reply is written as respond.for has it,
# whether its status has a body or not
law sent_as_for:
  for +none: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  {Step.step.text.sent(False{}, Step.step.shape.of(False{}, none), status, hs,
      body)
    == Http.respond.for(False{}, none, status, hs, body) : String}

def sent_as_for(none, status, hs, body):
  match none:
    case True{}:
      Laws.other_bare(False{}, status, hs, 0n)
    case False{}:
      Laws.unbare_as_before(False{}, status, hs, body)

# shaping a reply to a method that is not HEAD changes nothing written
law shaped_same:
  for +method: String
  for +e: {False{} == String.eq(method, "HEAD") : Bool}
  for +reply: Http.Reply
  {Http.respond.of(Http.reply.for(method, reply))
    == Http.respond.of(reply) : String}

def shaped_same(method, e, reply):
  %Shape.shape_other(method, e, reply) : {
    Http.respond.of(Http.reply.for(method, reply))
      == Http.respond.of(_) : String}
  {==}

# laws/ReplyEndsWhereItSays.bend's `ended_text`, for a method that is not HEAD
law ended:
  for +method: String
  for +e: {False{} == String.eq(method, "HEAD") : Bool}
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  {Http.respond.for(False{}, Http.status.nocontent(status), status, hs, body)
    == Http.respond.of(Http.reply.for(method, Http.Reply{status, hs, body}))
    : String}

def ended(method, e, status, hs, body):
  %Equal.sym(Bool, False{}, String.eq(method, "HEAD"), e) : {
    Http.respond.for(False{}, Bool.or(_, Http.status.nocontent(status)),
      status, hs, body)
    == Http.respond.of(Http.reply.for(method, Http.Reply{status, hs, body}))
    : String}
  Ends.ended_text(method, status, hs, body)

# a reply of its own to a method that is not HEAD, with a status and fields
law own_reply:
  for +method: String
  for +e: {False{} == String.eq(method, "HEAD") : Bool}
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  {Step.step.text.sent(False{},
      Step.step.shape.of(String.eq(method, "HEAD"),
        Http.status.nocontent(status)), status, hs, body)
    == Http.respond.of(Http.Reply{status, hs, body}) : String}

def own_reply(method, e, status, hs, body):
  +none = Http.status.nocontent(status)
  %e : {Step.step.text.sent(False{}, Step.step.shape.of(_, none), status, hs,
      body)
    == Http.respond.of(Http.Reply{status, hs, body}) : String}
  Equal.trans(String,
    Step.step.text.sent(False{}, Step.step.shape.of(False{}, none), status, hs,
      body),
    Http.respond.for(False{}, none, status, hs, body),
    Http.respond.of(Http.Reply{status, hs, body}),
    sent_as_for(none, status, hs, body),
    Equal.trans(String,
      Http.respond.for(False{}, none, status, hs, body),
      Http.respond.of(Http.reply.for(method, Http.Reply{status, hs, body})),
      Http.respond.of(Http.Reply{status, hs, body}),
      ended(method, e, status, hs, body),
      shaped_same(method, e, Http.Reply{status, hs, body})))

def Laws.own_as_before(method, e, reply):
  match reply:
    case Http.Torn{why}:
      shaped_same(method, e, Http.Torn{why})
    case Http.Reply{+status, +headers, +body}:
      own_reply(method, e, status, headers, body)
