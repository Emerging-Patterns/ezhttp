# A HEAD that the server itself refuses, with 400, 408, 413 or 431, is
# answered with the head alone, which says the length the body would have had
# (RFC 9110 §9.3.2, laws/HeadSaysTheLength.bend); a request of any other method
# is refused as before, head and body. The method of a refused request is read
# off its request line, when that is a method, a target and an HTTP/1 version
# (laws/RequestLineIsThreeWords.bend): the rest of the head may be what it is
# refused for. For a 408, 413 or 431 the line has to have arrived up to its
# CRLF. For a 400 nothing more of the request is to come, or its head has
# ended, so the line ends where the text does if not before. A request whose
# line is not such a one has no method that is known, and is answered with head
# and body. So is one a JavaScript build refuses for its size
# (laws/JavaScriptHeadsAreSmaller.bend), 414 or 431, which makes no text of it.
#
# src/server.bend and src/held.bend keep the text the method is read from and
# write what `step.answer.sent` makes of it: trusted, as their sends are.
#
# also rests on: laws/OwnRepliesAdorned.bend (a hook keeps the status, and
# gives no field that says the framing)
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ./defs/CharacterAbsent.bend as Absent

# whether the server refuses a request with this status
def refusal(+status: U32) -> Bool:
  Bool.or(U32.is_eq(status, 400), Bool.or(U32.is_eq(status, 408),
    Bool.or(U32.is_eq(status, 413), Bool.or(U32.is_eq(status, 414),
      U32.is_eq(status, 431)))))

# --- the method of a refused request ---

# LAW: a request line that is a method, a target and a version says that method
law said:
  for +method: String
  for +target: String
  for +version: String
  for +em: {True{} == Absent.avoids(method, ' ') : Bool}
  for +et: {True{} == Absent.avoids(target, ' ') : Bool}
  for +ev: {True{} == Absent.avoids(version, ' ') : Bool}
  for token: {True{} == Http.method.ok(method) : Bool}
  for one: {True{} == Http.version.ok(Http.first(String.split(version, '\r')))
    : Bool}
  {Step.step.method.said(
      method ++ SCon{' ', target ++ SCon{' ', version}}) == method : String}

# LAW: and one that is not says none
law not_said:
  for +line: String
  for bad: {False{} == Http.line.ok(line) : Bool}
  {Step.step.method.said(line) == "" : String}

# LAW: for a 408, 413 or 431 it is what the line says that has ended at a CRLF,
# whatever follows
law known:
  for +raw: String
  for +line: String
  for +rest: String
  for e: {Http.Cut{line, rest} == Http.divide(Http.head.open(raw), "\r\n")
    : Http.Cut}
  {Step.step.method.text(raw) == Step.step.method.said(line) : String}

# LAW: none is known while the line has not ended
law unended:
  for raw: String
  for e: {Http.NoCut{} == Http.divide(Http.head.open(raw), "\r\n") : Http.Cut}
  {Step.step.method.text(raw) == "" : String}

# LAW: for a 400 it is what the first line says, ended or not
law at_end:
  for +raw: String
  for +line: String
  for e: {line == Http.first(String.lines(Http.head.open(raw)))
    : String}
  {Step.step.method.ended(raw) == Step.step.method.said(line) : String}

# LAW: the method of a request that did not parse is the one its line says
law asked_bad:
  for why: String
  for line: String
  {Step.step.method.asked(Http.Bad{why}, line)
    == Step.step.method.ended(line) : String}

# LAW: and that of one that did is its own
law asked_good:
  for method: String
  for target: String
  for headers: List<&2, Http.Header>
  for body: String
  for line: String
  {Step.step.method.asked(Http.Request{method, target, headers, body}, line)
    == method : String}

# --- what is written ---

# LAW: to HEAD a reply of the server's own, of a status with a body, is its
# head for a body of that length, and nothing after it
law head_alone:
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  for e: {False{} == Http.status.nocontent(status) : Bool}
  {Step.step.answer.sent("HEAD", Http.Reply{status, hs, body})
    == Step.step.bare.head(False{}, Step.Counted{}, status, hs,
      Http.utf8.len(body)) : String}

# LAW: to any other method it is that head, when the body has octets, and then
# the body
law head_then_body:
  for +method: String
  for +em: {False{} == String.eq(method, "HEAD") : Bool}
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  for +n: {False{} == Http.status.nocontent(status) : Bool}
  for +some: {False{} == Nat.is_eq(Http.utf8.len(body), 0n) : Bool}
  for +k: {hs == Step.step.own(hs) : List<&2, Http.Header>}
  for +s: {[] == Step.step.stated(hs) : List<&2, Http.Header>}
  {Step.step.answer.sent(method, Http.Reply{status, hs, body})
    == Step.step.answer.sent("HEAD", Http.Reply{status, hs, body}) ++ body
    : String}

# LAW: none of 400, 408, 413, 414 and 431, the statuses the server refuses
# with, is one of a status with no body
law refusals_have_bodies:
  for +status: U32
  for +e: {True{} == refusal(status) : Bool}
  {Http.status.nocontent(status) == False{} : Bool}

# LAW: the fields a hook may give a refusal say no length, so the two laws
# above hold of a reply a hook has had (laws/OwnRepliesAdorned.bend)
law hook_says_no_length:
  for +hs: List<&2, Http.Header>
  {Step.step.fields(hs) == Step.step.own(Step.step.fields(hs))
    : List<&2, Http.Header>}
  & {[] == Step.step.stated(Step.step.fields(hs)) : List<&2, Http.Header>}
