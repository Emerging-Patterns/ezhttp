# proofs of laws/ReplyHasOneLength.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../laws/ReplyHasOneLength.bend as Laws
import ../laws/defs/LastCoding.bend as D
import ./AbsoluteFormTargetAccepted.bend as Named
import ./ReplyHeadWrittenOnce.bend as Once
import ./lemmas/TrimmedBlanks.bend as T
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/FieldNames.bend as N
import ./lemmas/WalksOverAppendedText.bend as W

# so a field that is kept has neither name
law kept.at:
  for d: Bool
  for +name: String
  for +value: String
  for +t: List<&2, Http.Header>
  for +ed: {d == Next.next.lengthy(Http.blanks.skip(name)) : Bool}
  for ih: {False{} == Next.next.says(Step.step.own(t)) : Bool}
  {False{} == Next.next.says(Step.step.own.at(d, Http.H{name, value},
    Step.step.own(t))) : Bool}

def kept.at(d, name, value, t, ed, ih):
  match d:
    case True{}:
      ih
    case False{}:
      %ed : {False{} == Bool.or(_, Next.next.says(Step.step.own(t))) : Bool}
      ih

def Laws.asked_once(hs):
  N.asked(hs)

def Laws.none_left(hs):
  match hs:
    case []:
      {==}
    case Http.H{+name, +value} <> +t:
      kept.at(Next.next.lengthy(Http.blanks.skip(name)), name, value, t, {==},
        Laws.none_left(t))

def Laws.others_kept(name, value, t, e):
  %e : {Step.step.own.at(_, Http.H{name, value}, Step.step.own(t))
    == Http.H{name, value} <> Step.step.own(t) : List<&2, Http.Header>}
  {==}

# a name that does not start with a text is not that text with something after
law unstarted.at:
  for same: Bool
  for +ps: String
  for +cs: String
  for e: {False{} == String.starts_with.go.if(ps, String.to_lower(cs), same)
    : Bool}
  for ih: @e2: {False{} == String.starts_with(String.to_lower(cs), ps)
    : Bool} -> {N.name.after(Http.target.after(ps, cs)) == False{}
    : Bool}
  {N.name.after(Http.target.same(same,
    _u => Http.target.after(ps, cs))) == False{} : Bool}

def unstarted.at(same, ps, cs, e, ih):
  match same:
    case True{}:
      ih(e)
    case False{}:
      {==}

law unstarted:
  for p: String
  for s: String
  for e: {False{} == String.starts_with(String.to_lower(s), p) : Bool}
  {N.name.after(Http.target.after(p, s)) == False{} : Bool}

def unstarted(p, s, e):
  match p s:
    case SNil{} SNil{}:
      M1.eq.bit.absurd(&2, {N.name.after(Some{""}) == False{} : Bool},
        e)
    case SNil{} SCon{+c, +cs}:
      M1.eq.bit.absurd(&2, {N.name.after(Some{SCon{c, cs}}) == False{}
        : Bool}, e)
    case SCon{_, _} SNil{}:
      {==}
    case SCon{+a, +ps} SCon{+c, +cs}:
      unstarted.at(Char.is_eq(Char.to_lower(c), a), ps, cs, e,
        e2 => unstarted(ps, cs, e2))

def Laws.other_names(name, c, t):
  +k = Http.blanks.skip(name)
  %N.lengthy_is(k) : {_ == False{} : Bool}
  %Equal.sym(Bool, N.name.after(Http.target.after("content-length", k)),
    False{}, unstarted("content-length", k, c)) :
    {Bool.or(_, N.name.after(Http.target.after("transfer-encoding", k)))
      == False{} : Bool}
  unstarted("transfer-encoding", k, t)

def Laws.stream_own(_old, _on, _status, _hs):
  {==}

def Laws.octets_own(on, status, hs, n):
  %N.asked(hs) : {Step.step.octets.head(on, status, hs, n)
    == Http.respond.head.for(on, False{}, status, _, n) : String}
  {==}

def Laws.head_uncounted(on, status, hs):
  Once.head(on, status,
    List.append(&2, Http.Header, Step.step.own(hs), Step.step.stated(hs)), 0n,
    True{}, "")

def Laws.not_modified(on, hs, _n):
  Once.head(on, 304,
    List.append(&2, Http.Header, Step.step.own(hs), Step.step.stated(hs)), 0n,
    True{}, "")

def Laws.no_content(on, hs, _n):
  Once.head(on, 204, Step.step.own(hs), 0n,
    Http.respond.unsaid(on, True{}, 0n), "")

law one.at:
  for ok: Bool
  for +v: String
  {Nat.is_le(List.length(&2, Http.Header, Step.step.stated.one(ok, v)), 1n)
    == True{} : Bool}

def one.at(ok, v):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.stated_once(values):
  match values:
    case []:
      {==}
    case +v <> +t:
      +first = Http.blanks.trim(v)
      one.at(Bool.and(Bool.not(String.is_empty(first)),
        Bool.and(Step.step.digits(first), Step.step.same(t, first))), first)

def Laws.stated_number(value, a, d):
  +first = Http.blanks.trim(value)
  %a : {Step.step.stated.one(Bool.and(Bool.not(_),
      Bool.and(Step.step.digits(first), True{})), first)
    == [Http.H{"Content-Length", first}] : List<&2, Http.Header>}
  %d : {Step.step.stated.one(Bool.and(_, True{}), first)
    == [Http.H{"Content-Length", first}] : List<&2, Http.Header>}
  {==}

# a field that may not be said is not
law not_said:
  for a: Bool
  for +v: String
  {Step.step.stated.one(Bool.and(a, False{}), v) == []
    : List<&2, Http.Header>}

def not_said(a, v):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.stated_junk(value, t, d):
  +first = Http.blanks.trim(value)
  %d : {Step.step.stated.one(Bool.and(Bool.not(String.is_empty(first)),
      Bool.and(_, Step.step.same(t, first))), first) == []
    : List<&2, Http.Header>}
  not_said(Bool.not(String.is_empty(first)), first)

# nor when the third part is not so
law not_said.last:
  for a: Bool
  for b: Bool
  for +v: String
  {Step.step.stated.one(Bool.and(a, Bool.and(b, False{})), v) == []
    : List<&2, Http.Header>}

def not_said.last(a, b, v):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def Laws.stated_differ(first, second, t, e):
  +f = Http.blanks.trim(first)
  %e : {Step.step.stated.one(Bool.and(Bool.not(String.is_empty(f)),
      Bool.and(Step.step.digits(f), Bool.and(_, Step.step.same(t, f)))), f)
    == [] : List<&2, Http.Header>}
  not_said.last(Bool.not(String.is_empty(f)), Step.step.digits(f), f)
