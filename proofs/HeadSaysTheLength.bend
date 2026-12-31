# proofs of laws/HeadSaysTheLength.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ./lemmas/FieldNames.bend as N
import ../laws/HeadSaysTheLength.bend as Laws
import ../laws/HeadAndNoContentHaveNoBody.bend as Shape
import ../laws/ReplyEndsWhereItSays.bend as Ends
import ../laws/ReplyHeadWrittenOnce.bend as Written
import ./HeadAndNoContentHaveNoBody.bend as ProvedShape
import ./ReplyEndsWhereItSays.bend as ProvedEnds
import ./ReplyHeadWrittenOnce.bend as Once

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

def Laws.head_is_gets(on, status, hs, n, e):
  +own = Step.step.own(hs)
  %e : {Step.step.counted.head(on, status, hs, n, _)
    == Step.step.octets.head(on, status, hs, n) : String}
  %Equal.sym(List<&2, Http.Header>,
    Step.step.own.if(Next.next.says(hs), hs), own, N.asked(hs)) :
    {Http.respond.head.with.quick(on, status, own, n, False{}, "")
      == Http.respond.head.for(on, False{}, status, _, n) : String}
  %said(on, n, e) : {Http.respond.head.with.quick(on, status, own, n, False{},
      "")
    == Http.respond.head.with(on, status, own, n, _, "") : String}
  Once.head(on, status, own, n, False{}, "")

def Laws.text_counted(on, status, hs, body):
  {==}

def Laws.unbare_as_before(on, status, hs, body):
  +own = Step.step.own(hs)
  %Equal.sym(List<&2, Http.Header>,
    Step.step.own.if(Next.next.says(hs), hs), own, N.asked(hs)) :
    {Http.respond.for.quick(on, False{}, status, _, body)
      == Http.respond.for(on, False{}, status, own, body) : String}
  Written.reply(on, False{}, status, own, body)

law nothing_after:
  for hs: List<&2, Http.Header>
  {List.append(&2, Http.Header, hs, []) == hs : List<&2, Http.Header>}

def nothing_after(hs):
  match hs:
    case []:
      {==}
    case +h <> +t:
      Equal.cong(List<&2, Http.Header>, List<&2, Http.Header>, r => h <> r,
        List.append(&2, Http.Header, t, []), t, nothing_after(t))

# a 204 or a 304 of a reply with no field that says its length is its head
law bare_as_before:
  for unchanged: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +k: {hs == Step.step.own(hs) : List<&2, Http.Header>}
  for +s: {[] == Step.step.stated(hs) : List<&2, Http.Header>}
  {Step.step.nocontent.head(False{}, status, hs, unchanged)
    == Http.respond.head.for(False{}, True{}, status, hs, 0n) : String}

def bare_as_before(unchanged, status, hs, k, s):
  match unchanged:
    case True{}:
      %k : {Http.respond.head.with.quick(False{}, status,
          List.append(&2, Http.Header, _, Step.step.stated(hs)), 0n, True{}, "")
        == Http.respond.head.for(False{}, True{}, status, hs, 0n) : String}
      %s : {Http.respond.head.with.quick(False{}, status,
          List.append(&2, Http.Header, hs, _), 0n, True{}, "")
        == Http.respond.head.for(False{}, True{}, status, hs, 0n) : String}
      %Equal.sym(List<&2, Http.Header>,
        List.append(&2, Http.Header, hs, []), hs, nothing_after(hs)) :
        {Http.respond.head.with.quick(False{}, status, _, 0n, True{}, "")
          == Http.respond.head.for(False{}, True{}, status, hs, 0n) : String}
      Once.head(False{}, status, hs, 0n, True{}, "")
    case False{}:
      %k : {Http.respond.head.with.quick(False{}, status, _, 0n, True{}, "")
        == Http.respond.head.for(False{}, True{}, status, hs, 0n) : String}
      Once.head(False{}, status, hs, 0n, True{}, "")

# to a method that is not HEAD a text reply is written as respond.for has it,
# whether its status has a body or not
law sent_as_for:
  for +none: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  for +k: {hs == Step.step.own(hs) : List<&2, Http.Header>}
  for +s: {[] == Step.step.stated(hs) : List<&2, Http.Header>}
  {Step.step.text.sent(False{}, Step.step.shape.of(False{}, none), status, hs,
      body)
    == Http.respond.for(False{}, none, status, hs, body) : String}

def sent_as_for(none, status, hs, body, k, s):
  match none:
    case True{}:
      bare_as_before(U32.is_eq(status, 304), status, hs, k, s)
    case False{}:
      Equal.trans(String,
        Step.step.text.sent(False{}, Step.Whole{}, status, hs, body),
        Http.respond.for(False{}, False{}, status, Step.step.own(hs), body),
        Http.respond.for(False{}, False{}, status, hs, body),
        Laws.unbare_as_before(False{}, status, hs, body),
        Equal.cong(List<&2, Http.Header>, String,
          x => Http.respond.for(False{}, False{}, status, x, body),
          Step.step.own(hs), hs,
          Equal.sym(List<&2, Http.Header>, hs, Step.step.own(hs), k)))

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
  for +k: {hs == Step.step.own(hs) : List<&2, Http.Header>}
  for +s: {[] == Step.step.stated(hs) : List<&2, Http.Header>}
  {Step.step.text.sent(False{},
      Step.step.shape.of(String.eq(method, "HEAD"),
        Http.status.nocontent(status)), status, hs, body)
    == Http.respond.of(Http.Reply{status, hs, body}) : String}

def own_reply(method, e, status, hs, body, k, s):
  +none = Http.status.nocontent(status)
  %e : {Step.step.text.sent(False{}, Step.step.shape.of(_, none), status, hs,
      body)
    == Http.respond.of(Http.Reply{status, hs, body}) : String}
  Equal.trans(String,
    Step.step.text.sent(False{}, Step.step.shape.of(False{}, none), status, hs,
      body),
    Http.respond.for(False{}, none, status, hs, body),
    Http.respond.of(Http.Reply{status, hs, body}),
    sent_as_for(none, status, hs, body, k, s),
    Equal.trans(String,
      Http.respond.for(False{}, none, status, hs, body),
      Http.respond.of(Http.reply.for(method, Http.Reply{status, hs, body})),
      Http.respond.of(Http.Reply{status, hs, body}),
      ended(method, e, status, hs, body),
      shaped_same(method, e, Http.Reply{status, hs, body})))

def Laws.own_as_before(method, e, status, hs, body, k, s):
  own_reply(method, e, status, hs, body, k, s)

def Laws.torn_as_before(method, e, why):
  shaped_same(method, e, Http.Torn{why})
