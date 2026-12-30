# proofs of laws/AbsoluteFormTargetAccepted.bend
import Base
import ./lemmas/BaseEqualities.bend as M1
import ../src/http.bend as Http
import ../laws/AbsoluteFormTargetAccepted.bend as Laws

# both sides of a true `and`, the first
def and_first(
  a: Bool,
  -b: Bool,
  e: {True{} == Bool.and(a, b) : Bool}
) -> {True{} == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

# and the second
def and_second(
  a: Bool,
  -b: Bool,
  e: {True{} == Bool.and(a, b) : Bool}
) -> {True{} == b : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      M1.eq.bit.absurd(&2, {True{} == b : Bool}, Equal.sym(Bool, True{}, False{}, e))

# a character that isn't one
def not_false(
  a: Bool,
  e: {True{} == Bool.not(a) : Bool}
) -> {False{} == a : Bool}:
  match a:
    case True{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case False{}:
      {==}

# the two ways to leave a field out are one
law same_kept:
  for drop: Bool
  for h: Http.Header
  for rest: List<&2, Http.Header>
  {Http.target.unhosted.at(drop, h, rest) == Laws.kept(drop, h, rest)
    : List<&2, Http.Header>}

def same_kept(drop, h, rest):
  match drop:
    case True{}:
      {==}
    case False{}:
      {==}

# and one character more of it
law same_step:
  for same: Bool
  for +ps: String
  for +cs: String
  for ih: {Http.target.whole(Http.target.after(ps, cs))
    == String.eq(String.to_lower(cs), ps) : Bool}
  {Http.target.whole(Http.target.same(same, _u => Http.target.after(ps, cs)))
    == String.eq.go(String.to_lower(cs), ps, same) : Bool}

def same_step(same, ps, cs, ih):
  match same:
    case False{}:
      {==}
    case True{}:
      ih

# a prefix that is the whole text is that text, in lower case
law whole_is_eq:
  for p: String
  for s: String
  {Http.target.whole(Http.target.after(p, s))
    == String.eq(String.to_lower(s), p) : Bool}

def whole_is_eq(p, s):
  match p s:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, _} SNil{}:
      {==}
    case SCon{+a, +ps} SCon{+c, +cs}:
      same_step(Char.is_eq(Char.to_lower(c), a), ps, cs, whole_is_eq(ps, cs))

# the fields but for Host are the ones the law keeps
law unhosted_others:
  for hs: List<&2, Http.Header>
  {Http.target.unhosted(hs) == Laws.others(hs) : List<&2, Http.Header>}

def unhosted_others(hs):
  match hs:
    case []:
      {==}
    case Http.H{+name, +value} <> +rest:
      %unhosted_others(rest) :
        {Http.target.unhosted(Http.H{name, value} <> rest)
          == Laws.kept(String.eq(String.to_lower(name), "host"),
            Http.H{name, value}, _) : List<&2, Http.Header>}
      %whole_is_eq("host", name) :
        {Http.target.unhosted(Http.H{name, value} <> rest)
          == Laws.kept(_, Http.H{name, value}, Http.target.unhosted(rest))
          : List<&2, Http.Header>}
      same_kept(Http.target.whole(Http.target.after("host", name)),
        Http.H{name, value}, Http.target.unhosted(rest))

# an authority is cut off before what ends it
law cut_at:
  for a: String
  for +end: Char
  for +rest: String
  for +e: {True{} == Laws.plain(a) : Bool}
  for +f: {True{} == Http.target.ends(end) : Bool}
  {Http.target.cut(a ++ SCon{end, rest})
    == Http.Aim{a, SCon{end, rest}} : Http.Cut2}

def cut_at(a, end, rest, e, f):
  match a:
    case SNil{}:
      %f : {Http.target.cut.at(_, end, rest, _u => Http.target.cut(rest))
        == Http.Aim{"", SCon{end, rest}} : Http.Cut2}
      {==}
    case SCon{+c, +cs}:
      +p = not_false(Http.target.ends(c),
        and_first(Bool.not(Http.target.ends(c)), Laws.plain(cs), e))
      %p : {Http.target.cut.at(_, c, cs ++ SCon{end, rest},
        _u => Http.target.cut(cs ++ SCon{end, rest}))
        == Http.Aim{SCon{c, cs}, SCon{end, rest}} : Http.Cut2}
      %Equal.sym(Http.Cut2, Http.target.cut(cs ++ SCon{end, rest}),
        Http.Aim{cs, SCon{end, rest}},
        cut_at(cs, end, rest,
          and_second(Bool.not(Http.target.ends(c)), Laws.plain(cs), e), f)) :
        {Http.target.cut.with(c, _)
          == Http.Aim{SCon{c, cs}, SCon{end, rest}} : Http.Cut2}
      {==}

# one with nothing after it is all authority
law cut_all:
  for a: String
  for +e: {True{} == Laws.plain(a) : Bool}
  {Http.target.cut(a) == Http.Aim{a, ""} : Http.Cut2}

def cut_all(a, e):
  match a:
    case SNil{}:
      {==}
    case SCon{+c, +cs}:
      +p = not_false(Http.target.ends(c),
        and_first(Bool.not(Http.target.ends(c)), Laws.plain(cs), e))
      %p : {Http.target.cut.at(_, c, cs, _u => Http.target.cut(cs))
        == Http.Aim{SCon{c, cs}, ""} : Http.Cut2}
      %Equal.sym(Http.Cut2, Http.target.cut(cs), Http.Aim{cs, ""},
        cut_all(cs,
          and_second(Bool.not(Http.target.ends(c)), Laws.plain(cs), e))) :
        {Http.target.cut.with(c, _) == Http.Aim{SCon{c, cs}, ""} : Http.Cut2}
      {==}

# a target that is a URI, not a path, is handed on as its parts say
law taken:
  for +method: String
  for +target: String
  for +a: String
  for +rest: String
  for +ls: List<&2, String>
  for body: String
  for +o: {False{} == String.starts_with(target, "/") : Bool}
  for s: {False{} == String.eq(target, "*") : Bool}
  for +h: {Some{Http.Aim{a, rest}} == Http.target.absolute(target)
    : Maybe<&2, Http.Cut2>}
  {Http.ask.line(method, target, ls, body)
    == Laws.handed(method, a, Http.target.asked(method, rest), ls, body)
    : Http.Request}

def taken(method, target, a, rest, ls, body, o, s, h):
  %o : {Http.ask.origin(method, target, ls, body,
    Http.target.form(method, target, _))
    == Laws.handed(method, a, Http.target.asked(method, rest), ls, body)
    : Http.Request}
  %s : {Http.ask.origin(method, target, ls, body,
    Http.target.other(method, _, target))
    == Laws.handed(method, a, Http.target.asked(method, rest), ls, body)
    : Http.Request}
  %h : {Http.ask.origin(method, target, ls, body, Http.target.some(_))
    == Laws.handed(method, a, Http.target.asked(method, rest), ls, body)
    : Http.Request}
  %o : {Http.ask.aimed(method,
    Http.target.taken(_, method, target, Http.head.list(ls)), ls, body)
    == Laws.handed(method, a, Http.target.asked(method, rest), ls, body)
    : Http.Request}
  %h : {Http.ask.aimed(method,
    Http.target.aimed(_, method, target, Http.head.list(ls)), ls, body)
    == Laws.handed(method, a, Http.target.asked(method, rest), ls, body)
    : Http.Request}
  %unhosted_others(Http.head.list(ls)) :
    {Http.ask.aimed(method, Http.Aimed{Http.target.asked(method, rest),
      Http.H{"host", a} <> Http.target.unhosted(Http.head.list(ls))}, ls, body)
      == Http.ask.frame(method, Http.target.asked(method, rest),
        Http.H{"host", a} <> _, Http.head.coding(ls),
        Http.head.values(ls, "content-length"), body) : Http.Request}
  {==}

# the parts of what follows a scheme, its authority cut off
law parted:
  for +a: String
  for +end: Char
  for +rest: String
  for e: {True{} == Laws.plain(a) : Bool}
  for f: {True{} == Http.target.ends(end) : Bool}
  for n: {True{} == Http.target.named(a) : Bool}
  {Some{Http.Aim{a, SCon{end, rest}}}
    == Http.target.checked(Http.target.cut(a ++ SCon{end, rest}))
    : Maybe<&2, Http.Cut2>}

def parted(a, end, rest, e, f, n):
  %Equal.sym(Http.Cut2, Http.target.cut(a ++ SCon{end, rest}),
    Http.Aim{a, SCon{end, rest}}, cut_at(a, end, rest, e, f)) :
    {Some{Http.Aim{a, SCon{end, rest}}} == Http.target.checked(_)
      : Maybe<&2, Http.Cut2>}
  %n : {Some{Http.Aim{a, SCon{end, rest}}}
    == Http.target.hosted(Http.Aim{a, SCon{end, rest}}, _)
    : Maybe<&2, Http.Cut2>}
  {==}

# and of an authority with nothing after it
law parted_all:
  for +a: String
  for e: {True{} == Laws.plain(a) : Bool}
  for n: {True{} == Http.target.named(a) : Bool}
  {Some{Http.Aim{a, ""}} == Http.target.checked(Http.target.cut(a))
    : Maybe<&2, Http.Cut2>}

def parted_all(a, e, n):
  %Equal.sym(Http.Cut2, Http.target.cut(a), Http.Aim{a, ""}, cut_all(a, e)) :
    {Some{Http.Aim{a, ""}} == Http.target.checked(_) : Maybe<&2, Http.Cut2>}
  %n : {Some{Http.Aim{a, ""}} == Http.target.hosted(Http.Aim{a, ""}, _)
    : Maybe<&2, Http.Cut2>}
  {==}

def Laws.ask_takes_http(method, a, p, ls, body, e, n):
  taken(method, "http://" ++ (a ++ SCon{'/', p}), a, SCon{'/', p}, ls, body,
    {==}, {==}, parted(a, '/', p, e, {==}, n))

def Laws.ask_takes_https(method, a, p, ls, body, e, n):
  taken(method, "https://" ++ (a ++ SCon{'/', p}), a, SCon{'/', p}, ls, body,
    {==}, {==}, parted(a, '/', p, e, {==}, n))

def Laws.ask_takes_empty_path(method, a, ls, body, e, n):
  taken(method, "http://" ++ a, a, "", ls, body, {==}, {==},
    parted_all(a, e, n))

def Laws.ask_takes_query_alone(method, a, q, ls, body, e, n):
  taken(method, "http://" ++ (a ++ SCon{'?', q}), a, SCon{'?', q}, ls, body,
    {==}, {==}, parted(a, '?', q, e, {==}, n))

def Laws.ask_rejects_unnamed(method, a, p, ls, body, e, n):
  %Equal.sym(Http.Cut2, Http.target.cut(a ++ SCon{'/', p}),
    Http.Aim{a, SCon{'/', p}}, cut_at(a, '/', p, e, {==})) :
    {Http.ask.origin(method, "http://" ++ (a ++ SCon{'/', p}), ls, body,
      Http.target.some(Http.target.checked(_)))
      == Http.Bad{"the request-target is not in origin-form"} : Http.Request}
  %n : {Http.ask.origin(method, "http://" ++ (a ++ SCon{'/', p}), ls, body,
    Http.target.some(Http.target.hosted(Http.Aim{a, SCon{'/', p}}, _)))
    == Http.Bad{"the request-target is not in origin-form"} : Http.Request}
  {==}
