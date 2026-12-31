# A serve may be given `adorn`, which gets every reply the server writes
# itself, a `400`, `408`, `413` or `431`, with the header fields it read of the
# request, none when it read none. A CORS field on a `413` is what it is for.
# A serve given none writes those replies as they are. A serve given one keeps
# the status and the framing: whatever `adorn` gives back, the reply has no
# Content-Length, Connection or Transfer-Encoding of its making and no field
# whose name is not a token (RFC 9110 §5.6.2), so the server's own
# Content-Length and `Connection: close` are all a reader sees. Every other
# field is there, in order, and the body is `adorn`'s.
#
# also rests on: laws/ReplyHeadFramesBody.bend (the head written for a reply),
# laws/BadRequestAnswers400.bend and laws/OversizedHeadsAreRefused.bend (the
# server's replies have no fields of their own)
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/safe.bend as Safe

# whether a field leaves a reply's framing alone
def harmless(h: Http.Header) -> Bool:
  Http.H{+name, _value} = h
  +low = {String.to_lower(name) : String}
  Bool.and(Bool.and(Bool.not(String.is_empty(name)), Safe.tchars(name)),
    Bool.not(Bool.or(String.eq(low, "content-length"),
      Bool.or(String.eq(low, "connection"),
        String.eq(low, "transfer-encoding")))))

# whether all do
def all_harmless(hs: List<&2, Http.Header>) -> Bool:
  match hs:
    case []:
      True{}
    case h <> t:
      Bool.and(harmless(h), all_harmless(t))

# LAW: a serve with no hook writes the server's replies as they are
law left_out:
  for seen: String
  for +status: U32
  for +why: String
  {Step.step.adorn(~Step.step.as.is, seen, Http.Reply{status, [], why})
    == Http.Reply{status, [], why} : Http.Reply}

# LAW: nor is the answer to a request that did not parse, the handler's
# requests being its own
law left_out_answers:
  for seen: String
  for req: Http.Request
  {Step.step.of.adorned(~Step.step.as.is, seen, req) == Step.step.of(req)
    : Step.Step}

# LAW: with one, the status stays the server's, and the fields are those of
# the hook's that may be there
law made:
  for status: U32
  for headers: List<&2, Http.Header>
  for body: String
  for other: U32
  for +more: List<&2, Http.Header>
  for text: String
  {Step.step.adorned(Http.Reply{status, headers, body},
    Http.Reply{other, more, text})
    == Http.Reply{status, Step.step.fields(more), text} : Http.Reply}

# LAW: what a hook makes that is no reply is not written
law not_a_reply:
  for own: Http.Reply
  for why: String
  {Step.step.adorned(own, Http.Torn{why}) == own : Http.Reply}

# LAW: none of those fields has a say in the framing
law only_harmless:
  for hs: List<&2, Http.Header>
  {all_harmless(Step.step.fields(hs)) == True{} : Bool}

# LAW: and every harmless one is there, before those after it
law harmless_kept:
  for +h: Http.Header
  for +t: List<&2, Http.Header>
  for e: {harmless(h) == True{} : Bool}
  {Step.step.fields(h <> t) == h <> Step.step.fields(t)
    : List<&2, Http.Header>}
