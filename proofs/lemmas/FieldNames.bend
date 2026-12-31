# what `next.lengthy` finds: a name with the blanks around it, in any letters
# (used by the proofs of laws/ReplyHasOneLength.bend and
# laws/ReplyEndsWhereItSays.bend)
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../../src/step.bend as Step
import ../../laws/defs/LastCoding.bend as D
import ../AbsoluteFormTargetAccepted.bend as Named
import ./TrimmedBlanks.bend as T
import ./BaseEqualities.bend as M1
import ./WalksOverAppendedText.bend as W

# --- a text apart from the blanks around it ---

# a text is some blanks and then what `blanks.skip` leaves of it
law lead:
  for s: String
  String

def lead(s):
  match s:
    case SNil{}:
      ""
    case SCon{+h, t}:
      Bool.pick(String, Http.blank(h), SCon{h, lead(t)}, "")

# the two parts of the text, by whether its first character is a blank
law split.at:
  for b: Bool
  for +h: Char
  for +t: String
  for e: {b == Http.blank(h) : Bool}
  for ih: {lead(t) ++ Http.blanks.skip(t) == t : String}
  {Bool.pick(String, b, SCon{h, lead(t)}, "")
    ++ Http.blanks.skip.step(b, h, t, _u => Http.blanks.skip(t))
    == SCon{h, t} : String}

def split.at(b, h, t, e, ih):
  match b:
    case True{}:
      Equal.cong(String, String, r => SCon{h, r},
        lead(t) ++ Http.blanks.skip(t), t, ih)
    case False{}:
      {==}

law split_skip:
  for s: String
  {lead(s) ++ Http.blanks.skip(s) == s : String}

def split_skip(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      split.at(Http.blank(h), h, t, {==}, split_skip(t))

# the blanks a text starts with are blanks
law lead.at:
  for b: Bool
  for +h: Char
  for +t: String
  for e: {b == Http.blank(h) : Bool}
  for ih: {D.blanks(lead(t)) == True{} : Bool}
  {D.blanks(Bool.pick(String, b, SCon{h, lead(t)}, "")) == True{} : Bool}

def lead.at(b, h, t, e, ih):
  match b:
    case False{}:
      {==}
    case True{}:
      %e : {Bool.and(_, D.blanks(lead(t))) == True{} : Bool}
      ih

law lead_blanks:
  for s: String
  {D.blanks(lead(s)) == True{} : Bool}

def lead_blanks(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      lead.at(Http.blank(h), h, t, {==}, lead_blanks(t))

# a text back to front twice is the text
law twice:
  for +s: String
  {String.reverse(String.reverse(s)) == s : String}

def twice(s):
  Equal.trans(String, String.reverse.go(String.reverse.go(s, ""), ""),
    String.reverse.go("", s ++ ""), s, T.go_go(s, "", ""), T.app_nil(s))

# the blanks a text ends with, after `blanks.cut`
law tail:
  for s: String
  String

def tail(s):
  String.reverse(lead(String.reverse(s)))

law split_cut:
  for +s: String
  {Http.blanks.cut(s) ++ tail(s) == s : String}

def split_cut(s):
  +r = String.reverse(s)
  +b = lead(r)
  +k = Http.blanks.skip(r)
  +one = Equal.cong(String, String, x => String.reverse(x), b ++ k, r,
    split_skip(r))
  +two = Equal.trans(String, String.reverse(k) ++ String.reverse(b),
    String.reverse(b ++ k), String.reverse(r),
    Equal.sym(String, String.reverse(b ++ k),
      String.reverse(k) ++ String.reverse(b), T.rev_tail(b, k)), one)
  Equal.trans(String, String.reverse(k) ++ String.reverse(b),
    String.reverse(r), s, two, twice(s))

law tail_blanks:
  for +s: String
  {D.blanks(tail(s)) == True{} : Bool}

def tail_blanks(s):
  T.go_blanks(lead(String.reverse(s)), "", lead_blanks(String.reverse(s)),
    {==})

# --- what is left out ---

# blanks may follow a name
law ends_blanks.at:
  for +c: Char
  for +t: String
  for +e: {Http.blank(c) == True{} : Bool}
  for ih: {Next.next.name.ends(t) == True{} : Bool}
  {Next.next.name.ends(SCon{c, t}) == True{} : Bool}

def ends_blanks.at(c, t, e, ih):
  %Equal.sym(Bool, Http.blank(c), True{}, e) :
    {Bool.or(Char.is_eq(c, ':'), Bool.and(Bool.or(_,
      Bool.or(Char.is_eq(c, '\r'), Bool.or(Char.is_eq(c, '\n'),
        Char.is_eq(c, '\0')))), Next.next.name.ends(t))) == True{} : Bool}
  %Equal.sym(Bool, Next.next.name.ends(t), True{}, ih) :
    {Bool.or(Char.is_eq(c, ':'), _) == True{} : Bool}
  W.or_true(Char.is_eq(c, ':'))

law ends_blanks:
  for q: String
  for +e: {D.blanks(q) == True{} : Bool}
  {Next.next.name.ends(q) == True{} : Bool}

def ends_blanks(q, e):
  match q:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      ends_blanks.at(c, t, M1.eq.and.left(D.blank(c), D.blanks(t), e),
        ends_blanks(t, M1.eq.and.right(D.blank(c), D.blanks(t), e)))

# what follows a name, after `target.after` has taken it off
law name.after:
  for after: Maybe<&2, String>
  Bool

def name.after(after):
  match after:
    case None{}:
      False{}
    case Some{rest}:
      Next.next.name.ends(rest)

# a name that is not the one so far stays so
law is_not:
  for want: String
  for name: String
  {Next.next.name.is(want, name, False{}) == False{} : Bool}

def is_not(want, name):
  match want name:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, _} SNil{}:
      {==}
    case SCon{_, _} SCon{_, _}:
      {==}

# step.name.is takes the name off as `target.after` does
law is.at:
  for same: Bool
  for ps: String
  for cs: String
  for ih: {Next.next.name.is(ps, cs, True{})
    == name.after(Http.target.after(ps, cs)) : Bool}
  {Next.next.name.is(ps, cs, same)
    == name.after(Http.target.same(same, _u => Http.target.after(ps, cs)))
    : Bool}

def is.at(same, ps, cs, ih):
  match same:
    case True{}:
      ih
    case False{}:
      is_not(ps, cs)

law is_after:
  for p: String
  for s: String
  {Next.next.name.is(p, s, True{}) == name.after(Http.target.after(p, s))
    : Bool}

def is_after(p, s):
  match p s:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, _} SNil{}:
      {==}
    case SCon{+a, +ps} SCon{+c, +cs}:
      is.at(Char.is_eq(Char.to_lower(c), a), ps, cs, is_after(ps, cs))

# `lengthy` by way of `target.after`
law lengthy_is:
  for +name: String
  {Bool.or(name.after(Http.target.after("content-length", name)),
    name.after(Http.target.after("transfer-encoding", name)))
    == Next.next.lengthy(name) : Bool}

def lengthy_is(name):
  %is_after("content-length", name) :
    {Bool.or(_, name.after(Http.target.after("transfer-encoding", name)))
      == Next.next.lengthy(name) : Bool}
  %is_after("transfer-encoding", name) :
    {Bool.or(Next.next.name.is("content-length", name, True{}), _)
      == Next.next.lengthy(name) : Bool}
  {==}

# a name that is all of a text is still found with blanks after it
law found.at:
  for same: Bool
  for +ps: String
  for +cs: String
  for +q: String
  for +eq: {D.blanks(q) == True{} : Bool}
  for e: {True{} == Http.target.whole(Http.target.same(same,
    _u => Http.target.after(ps, cs))) : Bool}
  for ih: @e2: {True{} == Http.target.whole(Http.target.after(ps, cs)) : Bool} ->
    {name.after(Http.target.after(ps, cs ++ q)) == True{} : Bool}
  {name.after(Http.target.same(same,
    _u => Http.target.after(ps, cs ++ q))) == True{} : Bool}

def found.at(same, ps, cs, q, eq, e, ih):
  match same:
    case True{}:
      ih(e)
    case False{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))

law found:
  for p: String
  for s: String
  for +q: String
  for +eq: {D.blanks(q) == True{} : Bool}
  for e: {True{} == Http.target.whole(Http.target.after(p, s)) : Bool}
  {name.after(Http.target.after(p, s ++ q)) == True{} : Bool}

def found(p, s, q, eq, e):
  match p s:
    case SNil{} SNil{}:
      ends_blanks(q, eq)
    case SNil{} SCon{_, _}:
      M1.eq.bit.absurd(&2, {name.after(Http.target.after("",
        s ++ q)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case SCon{_, _} SNil{}:
      M1.eq.bit.absurd(&2, {name.after(Http.target.after(p,
        s ++ q)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case SCon{+a, +ps} SCon{+c, +cs}:
      found.at(Char.is_eq(Char.to_lower(c), a), ps, cs, q, eq, e,
        e2 => found(ps, cs, q, eq, e2))

# a field whose trimmed name is `lower` in small letters is one `name.after`
# finds
law named:
  for +name: String
  for +lower: String
  for e: {True{} == String.eq(String.to_lower(Http.blanks.trim(name)), lower)
    : Bool}
  {name.after(Http.target.after(lower, Http.blanks.skip(name)))
    == True{} : Bool}

def named(name, lower, e):
  +k = Http.blanks.skip(name)
  +cut = Http.blanks.cut(k)
  +whole = Equal.trans(Bool, True{},
    String.eq(String.to_lower(cut), lower),
    Http.target.whole(Http.target.after(lower, cut)), e,
    Equal.sym(Bool, Http.target.whole(Http.target.after(lower, cut)),
      String.eq(String.to_lower(cut), lower), Named.whole_is_eq(lower, cut)))
  %split_cut(k) :
    {name.after(Http.target.after(lower, _)) == True{} : Bool}
  found(lower, cut, tail(k), tail_blanks(k), whole)

# a field whose trimmed name is one of the two is one `lengthy` finds
law says.length:
  for +name: String
  for +e: {True{} == String.eq(String.to_lower(Http.blanks.trim(name)),
    "content-length") : Bool}
  {Next.next.lengthy(Http.blanks.skip(name)) == True{} : Bool}

def says.length(name, e):
  +k = Http.blanks.skip(name)
  %lengthy_is(k) : {_ == True{} : Bool}
  %Equal.sym(Bool, name.after(Http.target.after("content-length", k)),
    True{}, named(name, "content-length", e)) :
    {Bool.or(_, name.after(Http.target.after("transfer-encoding", k)))
      == True{} : Bool}
  {==}

law says.coding:
  for +name: String
  for +e: {True{} == String.eq(String.to_lower(Http.blanks.trim(name)),
    "transfer-encoding") : Bool}
  {Next.next.lengthy(Http.blanks.skip(name)) == True{} : Bool}

def says.coding(name, e):
  +k = Http.blanks.skip(name)
  %lengthy_is(k) : {_ == True{} : Bool}
  %Equal.sym(Bool, name.after(Http.target.after("transfer-encoding", k)),
    True{}, named(name, "transfer-encoding", e)) :
    {Bool.or(name.after(Http.target.after("content-length", k)), _)
      == True{} : Bool}
  W.or_true(name.after(Http.target.after("content-length", k)))

# --- asked once ---

# fields none of which says a length are all written
law unsaid.at:
  for s: Bool
  for +name: String
  for +value: String
  for +t: List<&2, Http.Header>
  for +es: {s == Next.next.says(t) : Bool}
  for ed: {False{} == Next.next.lengthy(Http.blanks.skip(name)) : Bool}
  for ih: {Step.step.own.if(s, t) == Step.step.own(t)
    : List<&2, Http.Header>}
  {Step.step.own.if(s, Http.H{name, value} <> t)
    == Http.H{name, value} <> Step.step.own(t) : List<&2, Http.Header>}

def unsaid.at(s, name, value, t, es, ed, ih):
  match s:
    case True{}:
      %ed : {Step.step.own.at(_, Http.H{name, value}, Step.step.own(t))
        == Http.H{name, value} <> Step.step.own(t) : List<&2, Http.Header>}
      {==}
    case False{}:
      Equal.cong(List<&2, Http.Header>, List<&2, Http.Header>,
        r => Http.H{name, value} <> r, t, Step.step.own(t), ih)

law asked.at:
  for d: Bool
  for +name: String
  for +value: String
  for +t: List<&2, Http.Header>
  for +ed: {d == Next.next.lengthy(Http.blanks.skip(name)) : Bool}
  for ih: {Step.step.own.if(Next.next.says(t), t) == Step.step.own(t)
    : List<&2, Http.Header>}
  {Step.step.own.if(Bool.or(d, Next.next.says(t)), Http.H{name, value} <> t)
    == Step.step.own.at(d, Http.H{name, value}, Step.step.own(t))
    : List<&2, Http.Header>}

def asked.at(d, name, value, t, ed, ih):
  match d:
    case True{}:
      %ed : {Step.step.own.at(_, Http.H{name, value}, Step.step.own(t))
        == Step.step.own(t) : List<&2, Http.Header>}
      {==}
    case False{}:
      unsaid.at(Next.next.says(t), name, value, t, {==}, ed, ih)

# the answer handed on: what is written is what `step.own` would write
law asked:
  for hs: List<&2, Http.Header>
  {Step.step.own.if(Next.next.says(hs), hs) == Step.step.own(hs)
    : List<&2, Http.Header>}

def asked(hs):
  match hs:
    case []:
      {==}
    case Http.H{+name, +value} <> +t:
      asked.at(Next.next.lengthy(Http.blanks.skip(name)), name, value, t, {==},
        asked(t))
