# proofs of laws/OwnRepliesAdorned.bend
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/safe.bend as Safe
import ../laws/OwnRepliesAdorned.bend as Laws
import ./AbsoluteFormTargetAccepted.bend as Named
import ./MethodIsAToken.bend as Token

def Laws.left_out(_seen, _status, _why):
  {==}

def Laws.left_out_answers(_seen, req):
  match req:
    case Http.Bad{_}:
      {==}
    case Http.Request{_, _, _, _}:
      {==}

def Laws.made(_status, _headers, _body, _other, _more, _text):
  {==}

def Laws.not_a_reply(own, _why):
  match own:
    case Http.Reply{_, _, _}:
      {==}
    case Http.Torn{_}:
      {==}

# whether the server lets a field through is whether it is harmless
law may_is_harmless:
  for +h: Http.Header
  {Step.step.may(h) == Laws.harmless(h) : Bool}

def may_is_harmless(h):
  match h:
    case Http.H{+name, +value}:
      +low = {String.to_lower(name) : String}
          %Token.is_token(name) :
        {Step.step.may(Http.H{name, value})
          == Bool.and(_, Bool.not(Bool.or(String.eq(low, "content-length"),
            Bool.or(String.eq(low, "connection"),
              String.eq(low, "transfer-encoding"))))) : Bool}
      %Named.whole_is_eq("content-length", name) :
        {Step.step.may(Http.H{name, value})
          == Bool.and(Http.method.ok(name), Bool.not(Bool.or(_,
            Bool.or(String.eq(low, "connection"),
              String.eq(low, "transfer-encoding"))))) : Bool}
      %Named.whole_is_eq("connection", name) :
        {Step.step.may(Http.H{name, value})
          == Bool.and(Http.method.ok(name), Bool.not(Bool.or(
            Step.step.named(name, "content-length"),
            Bool.or(_, String.eq(low, "transfer-encoding"))))) : Bool}
      %Named.whole_is_eq("transfer-encoding", name) :
        {Step.step.may(Http.H{name, value})
          == Bool.and(Http.method.ok(name), Bool.not(Bool.or(
            Step.step.named(name, "content-length"),
            Bool.or(Step.step.named(name, "connection"), _)))) : Bool}
      {==}

# the rest of the list, once it is known whether a field may be there
law kept_harmless:
  for may: Bool
  for +h: Http.Header
  for +rest: List<&2, Http.Header>
  for e: {may == Laws.harmless(h) : Bool}
  for ih: {Laws.all_harmless(rest) == True{} : Bool}
  {Laws.all_harmless(Step.step.fields.at(may, h, rest)) == True{} : Bool}

def kept_harmless(may, h, rest, e, ih):
  match may:
    case False{}:
      ih
    case True{}:
      %e : {Bool.and(_, Laws.all_harmless(rest)) == True{} : Bool}
      ih

def Laws.only_harmless(hs):
  match hs:
    case []:
      {==}
    case +h <> +t:
      kept_harmless(Step.step.may(h), h, Step.step.fields(t),
        may_is_harmless(h), Laws.only_harmless(t))

def Laws.harmless_kept(h, t, e):
  +yes = Equal.trans(Bool, Step.step.may(h), Laws.harmless(h), True{},
    may_is_harmless(h), e)
  %Equal.sym(Bool, Step.step.may(h), True{}, yes) :
    {Step.step.fields.at(_, h, Step.step.fields(t)) == h <> Step.step.fields(t)
      : List<&2, Http.Header>}
  {==}
