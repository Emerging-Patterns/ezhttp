# proofs of laws/RefusedHeadHasNoBody.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../src/safe.bend as Safe
import ../laws/RefusedHeadHasNoBody.bend as Laws
import ../laws/RequestLineIsThreeWords.bend as Line
import ../laws/HeadSaysTheLength.bend as Len
import ../laws/SplitAtCharacter.bend as Split
import ../laws/defs/CharacterAbsent.bend as Absent
import ./RequestLineIsThreeWords.bend as _Three
import ./HeadSaysTheLength.bend as _Len
import ./SplitAtCharacter.bend as _Split
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/EqualMeansOne.bend as One
import ./lemmas/FieldNames.bend as N
import ./lemmas/FirstLine.bend as First

# --- the method ---

# the words of a line of three
law words:
  for +method: String
  for +target: String
  for +version: String
  for +em: {True{} == Absent.avoids(method, ' ') : Bool}
  for +et: {True{} == Absent.avoids(target, ' ') : Bool}
  for +ev: {True{} == Absent.avoids(version, ' ') : Bool}
  {String.split(method ++ SCon{' ', target ++ SCon{' ', version}}, ' ')
    == [method, target, version] : List<&2, String>}

def words(method, target, version, em, et, ev):
  +rest = {target ++ SCon{' ', version} : String}
  %Equal.sym(List<&2, String>, String.split(method ++ SCon{' ', rest}, ' '),
    method <> String.split(rest, ' '), Split.split_cut(method, ' ', rest,
      Equal.sym(Bool, True{}, Absent.avoids(method, ' '), em))) :
    {_ == [method, target, version] : List<&2, String>}
  %Equal.sym(List<&2, String>, String.split(rest, ' '),
    target <> String.split(version, ' '), Split.split_cut(target, ' ', version,
      Equal.sym(Bool, True{}, Absent.avoids(target, ' '), et))) :
    {method <> _ == [method, target, version] : List<&2, String>}
  %Equal.sym(List<&2, String>, String.split(version, ' '), [version],
    Split.split_whole(version, ' ',
      Equal.sym(Bool, True{}, Absent.avoids(version, ' '), ev))) :
    {method <> target <> _ == [method, target, version] : List<&2, String>}
  {==}

def Laws.said(method, target, version, em, et, ev, token, one):
  +line = {method ++ SCon{' ', target ++ SCon{' ', version}} : String}
  +v = {Http.version.ok(Http.first(String.split(version, '\r'))) : Bool}
  +ok = Equal.trans(Bool, Http.line.ok(line),
    Bool.and(v, Http.method.ok(method)), True{},
    Line.line_three(method, target, version, em, et, ev),
    Equal.trans(Bool, Bool.and(v, Http.method.ok(method)),
      Bool.and(True{}, Http.method.ok(method)), True{},
      Equal.cong(Bool, Bool, b => Bool.and(b, Http.method.ok(method)), v,
        True{}, Equal.sym(Bool, True{}, v, one)),
      Equal.sym(Bool, True{}, Http.method.ok(method), token)))
  %Equal.sym(Bool, Http.line.ok(line), True{}, ok) :
    {Step.step.method.line(_, String.split(line, ' ')) == method : String}
  %Equal.sym(List<&2, String>, String.split(line, ' '),
    [method, target, version], words(method, target, version, em, et, ev)) :
    {Http.first(_) == method : String}
  {==}

def Laws.not_said(line, bad):
  %bad : {Step.step.method.line(_, String.split(line, ' ')) == "" : String}
  {==}

def Laws.known(raw, line, rest, e):
  %e : {Step.step.method.cut(_) == Step.step.method.said(line) : String}
  {==}

def Laws.unended(raw, e):
  %e : {Step.step.method.cut(_) == "" : String}
  {==}

def Laws.at_end(raw, line, e):
  %Equal.sym(String, Step.step.method.first(Http.head.open(raw), ""),
    Http.first(String.lines(Http.head.open(raw))),
    First.first_line(Http.head.open(raw), ""))
    : {Step.step.method.said(_) == Step.step.method.said(line) : String}
  %e : {Step.step.method.said(_) == Step.step.method.said(line) : String}
  {==}

def Laws.asked_bad(_why, _line):
  {==}

def Laws.asked_good(_method, _target, _headers, _body, _line):
  {==}

# --- what is written ---

def Laws.head_alone(status, hs, body, e):
  %e : {Step.step.text.sent(False{}, Step.step.shape.of(True{}, _), status, hs,
      body)
    == Step.step.bare.head(False{}, Step.Counted{}, status, hs,
      Http.utf8.len(body)) : String}
  {==}

# one text after two is it after the second, after the first
law after:
  for x: String
  for +y: String
  for +z: String
  for +yz: String
  for e: {y ++ z == yz : String}
  {(x ++ y) ++ z == x ++ yz : String}

def after(x, y, z, yz, e):
  match x:
    case SNil{}:
      e
    case SCon{+h, t}:
      Equal.cong(String, String, r => SCon{h, r}, (t ++ y) ++ z, t ++ yz,
        after(t, y, z, yz, e))

# a head with a text after it is the head, then the text
law followed:
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +n: Nat
  for +none: Bool
  for +body: String
  {Http.respond.head.with(False{}, status, hs, n, none, "") ++ body
    == Http.respond.head.with(False{}, status, hs, n, none, body) : String}

def followed(status, hs, n, none, body):
  +l = {Http.headers.lines(Http.headers.flat(hs)) : String}
  +c = {Http.clen.line(n, none) : String}
  +conn = {Http.conn.line(False{}) : String}
  +code = {U32.show(status) : String}
  +why = {Http.reason(status) : String}
  +end = {"\r\n" ++ body : String}
  +a = {c ++ end : String}
  +b = {l ++ a : String}
  +d = {conn ++ b : String}
  +f = {"\r\n" ++ d : String}
  +g = {why ++ f : String}
  +h = {" " ++ g : String}
  +i = {code ++ h : String}
  after("HTTP/1.1 ", code ++ " " ++ why ++ "\r\n" ++ conn ++ l ++ c ++ "\r\n",
    body, i,
    after(code, " " ++ why ++ "\r\n" ++ conn ++ l ++ c ++ "\r\n", body, h,
      after(" ", why ++ "\r\n" ++ conn ++ l ++ c ++ "\r\n", body, g,
        after(why, "\r\n" ++ conn ++ l ++ c ++ "\r\n", body, f,
          after("\r\n", conn ++ l ++ c ++ "\r\n", body, d,
            after(conn, l ++ c ++ "\r\n", body, b,
              after(l, c ++ "\r\n", body, a,
                after(c, "\r\n", body, end, {==}))))))))

# the head of an octets reply of a reply that says no length of its own
law counted:
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +n: Nat
  for +k: {hs == Step.step.own(hs) : List<&2, Http.Header>}
  for +some: {False{} == Nat.is_eq(n, 0n) : Bool}
  {Step.step.octets.head(False{}, status, hs, n)
    == Http.respond.head.with(False{}, status, hs, n, False{}, "") : String}

def counted(status, hs, n, k, some):
  +mine = Equal.trans(List<&2, Http.Header>,
    Step.step.own.if(Next.next.says(hs), hs), Step.step.own(hs), hs,
    N.asked(hs), Equal.sym(List<&2, Http.Header>, hs, Step.step.own(hs), k))
  %Equal.sym(List<&2, Http.Header>,
    Step.step.own.if(Next.next.says(hs), hs), hs, mine) :
    {Http.respond.head.for(False{}, False{}, status, _, n)
      == Http.respond.head.with(False{}, status, hs, n, False{}, "") : String}
  %some : {Http.respond.head.with(False{}, status, hs, n, _, "")
    == Http.respond.head.with(False{}, status, hs, n, False{}, "") : String}
  {==}

def Laws.head_then_body(method, em, status, hs, body, n, some, k, s):
  +len = Http.utf8.len(body)
  +head = {Http.respond.head.with(False{}, status, hs, len, False{}, "")
    : String}
  +full = {Http.respond.head.with(False{}, status, hs, len, False{}, body)
    : String}
  +reply = {Http.Reply{status, hs, body} : Http.Reply}
  +got = {Step.step.answer.sent(method, reply) : String}
  +alone = {Step.step.answer.sent("HEAD", reply) : String}
  +whole = Equal.trans(String, Http.respond.of(reply),
    Http.respond(status, hs, body), full,
    Equal.cong(Bool, String, d => Http.respond.of.body(status, hs, body, d),
      Http.status.nocontent(status), False{},
      Equal.sym(Bool, False{}, Http.status.nocontent(status), n)),
    Equal.cong(Bool, String,
      z => Http.respond.head.with(False{}, status, hs, len, z, body),
      Nat.is_eq(len, 0n), False{},
      Equal.sym(Bool, False{}, Nat.is_eq(len, 0n), some)))
  +is_head = Equal.trans(String, alone,
    Step.step.bare.head(False{}, Step.Counted{}, status, hs, len), head,
    Laws.head_alone(status, hs, body, n),
    Equal.trans(String,
      Step.step.bare.head(False{}, Step.Counted{}, status, hs, len),
      Step.step.octets.head(False{}, status, hs, len), head,
      Len.head_is_gets(False{}, status, hs, len, some),
      counted(status, hs, len, k, some)))
  Equal.trans(String, got, full, alone ++ body,
    Equal.trans(String, got, Http.respond.of(reply), full,
      Len.own_as_before(method, em, status, hs, body, k, s), whole),
    Equal.sym(String, alone ++ body, full,
      Equal.trans(String, alone ++ body, head ++ body, full,
        Equal.cong(String, String, x => x ++ body, alone, head, is_head),
        followed(status, hs, len, False{}, body))))

# a status that is refused with is not this one, which is not refused with
law not_that:
  for same: Bool
  for +status: U32
  for +other: U32
  for +es: {same == U32.is_eq(status, other) : Bool}
  for +yes: {True{} == Laws.refusal(status) : Bool}
  for +no: {False{} == Laws.refusal(other) : Bool}
  {same == False{} : Bool}

def not_that(same, status, other, es, yes, no):
  match same:
    case False{}:
      {==}
    case True{}:
      +one = One.code_eq_true(status, other,
        Equal.sym(Bool, True{}, U32.is_eq(status, other), es))
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.trans(Bool, False{}, Laws.refusal(other), True{}, no,
          Equal.trans(Bool, Laws.refusal(other), Laws.refusal(status), True{},
            Equal.cong(U32, Bool, x => Laws.refusal(x), other, status,
              Equal.sym(U32, status, other, one)),
            Equal.sym(Bool, True{}, Laws.refusal(status), yes))))

def Laws.refusals_have_bodies(status, e):
  %Equal.sym(Bool, U32.is_eq(status, 204), False{},
    not_that(U32.is_eq(status, 204), status, 204, {==}, e, {==})) :
    {Bool.or(_, U32.is_eq(status, 304)) == False{} : Bool}
  not_that(U32.is_eq(status, 304), status, 304, {==}, e, {==})

# --- the fields a hook gives say no length ---

# a character's part in a token
def held(c: Char) -> Bool:
  match c:
    case Chr{cp}:
      Safe.tchar(cp)

# whether two bits that are both asked are True: the first
law first_true:
  for ok: Bool
  for +rest: Bool
  for e: {True{} == Safe.all.step(ok, _u => rest) : Bool}
  {True{} == ok : Bool}

def first_true(ok, rest, e):
  match ok:
    case True{}:
      {==}
    case False{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))

# and the second
law then_true:
  for ok: Bool
  for +rest: Bool
  for e: {True{} == Safe.all.step(ok, _u => rest) : Bool}
  {True{} == rest : Bool}

def then_true(ok, rest, e):
  match ok:
    case True{}:
      e
    case False{}:
      M1.eq.bit.absurd(&2, {True{} == rest : Bool},
        Equal.sym(Bool, True{}, False{}, e))

# a token's character is none that a token may not hold
law not_at:
  for same: Bool
  for +c: Char
  for +d: Char
  for +es: {same == Char.is_eq(c, d) : Bool}
  for +yes: {True{} == held(c) : Bool}
  for +no: {False{} == held(d) : Bool}
  {same == False{} : Bool}

def not_at(same, c, d, es, yes, no):
  match same:
    case False{}:
      {==}
    case True{}:
      +one = One.char_eq_true(c, d,
        Equal.sym(Bool, True{}, Char.is_eq(c, d), es))
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.trans(Bool, False{}, held(d), True{}, no,
          Equal.trans(Bool, held(d), held(c), True{},
            Equal.cong(Char, Bool, x => held(x), d, c,
              Equal.sym(Char, c, d, one)),
            Equal.sym(Bool, True{}, held(c), yes))))

# the same, asking
law not_it:
  for +c: Char
  for +d: Char
  for +yes: {True{} == held(c) : Bool}
  for +no: {False{} == held(d) : Bool}
  {Char.is_eq(c, d) == False{} : Bool}

def not_it(c, d, yes, no):
  not_at(Char.is_eq(c, d), c, d, {==}, yes, no)

# so it is no blank
law no_blank:
  for +c: Char
  for +yes: {True{} == held(c) : Bool}
  {Http.blank(c) == False{} : Bool}

def no_blank(c, yes):
  %Equal.sym(Bool, Char.is_eq(c, ' '), False{}, not_it(c, ' ', yes, {==})) :
    {Bool.or(_, Char.is_eq(c, '\t')) == False{} : Bool}
  not_it(c, '\t', yes, {==})

# a name is not ended by a token's characters
law ends_token:
  for s: String
  for e: {True{} == Safe.tchars(s) : Bool}
  {Next.next.name.ends(s) == String.is_empty(s) : Bool}

def ends_token(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+cp}, +t}:
      +c = {Chr{cp} : Char}
      +yes = {first_true(Safe.tchar(cp), Safe.tchars(t), e)
        : {True{} == held(c) : Bool}}
      %Equal.sym(Bool, Char.is_eq(c, ':'), False{},
        not_it(c, ':', yes, {==})) :
        {Bool.or(_, Bool.and(Next.next.name.blank(c), Next.next.name.ends(t)))
          == False{} : Bool}
      %Equal.sym(Bool, Http.blank(c), False{}, no_blank(c, yes)) :
        {Bool.and(Bool.or(_, Bool.or(Char.is_eq(c, '\r'),
          Bool.or(Char.is_eq(c, '\n'), Char.is_eq(c, '\0')))),
          Next.next.name.ends(t)) == False{} : Bool}
      %Equal.sym(Bool, Char.is_eq(c, '\r'), False{},
        not_it(c, '\r', yes, {==})) :
        {Bool.and(Bool.or(_, Bool.or(Char.is_eq(c, '\n'),
          Char.is_eq(c, '\0'))), Next.next.name.ends(t)) == False{} : Bool}
      %Equal.sym(Bool, Char.is_eq(c, '\n'), False{},
        not_it(c, '\n', yes, {==})) :
        {Bool.and(Bool.or(_, Char.is_eq(c, '\0')), Next.next.name.ends(t))
          == False{} : Bool}
      %Equal.sym(Bool, Char.is_eq(c, '\0'), False{},
        not_it(c, '\0', yes, {==})) :
        {Bool.and(_, Next.next.name.ends(t)) == False{} : Bool}
      {==}

# so what `target.after` leaves of a token ends a name only when it is empty
law after_at:
  for same: Bool
  for ps: String
  for cs: String
  for ih: {N.name.after(Http.target.after(ps, cs))
    == Http.target.whole(Http.target.after(ps, cs)) : Bool}
  {N.name.after(Http.target.same(same, _u => Http.target.after(ps, cs)))
    == Http.target.whole(Http.target.same(same,
      _u => Http.target.after(ps, cs))) : Bool}

def after_at(same, ps, cs, ih):
  match same:
    case True{}:
      ih
    case False{}:
      {==}

# the same, walking both
law after_token:
  for p: String
  for s: String
  for e: {True{} == Safe.tchars(s) : Bool}
  {N.name.after(Http.target.after(p, s))
    == Http.target.whole(Http.target.after(p, s)) : Bool}

def after_token(p, s, e):
  match p s:
    case SNil{} rest:
      ends_token(rest, e)
    case SCon{_, _} SNil{}:
      {==}
    case SCon{+a, +ps} SCon{Chr{+cp}, +cs}:
      after_at(Char.is_eq(Char.to_lower(Chr{cp}), a), ps, cs,
        after_token(ps, cs, then_true(Safe.tchar(cp), Safe.tchars(cs), e)))

# a token starts with no blank
law skip_token:
  for s: String
  for e: {True{} == Safe.tchars(s) : Bool}
  {Http.blanks.skip(s) == s : String}

def skip_token(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+cp}, +t}:
      +c = {Chr{cp} : Char}
      +yes = {first_true(Safe.tchar(cp), Safe.tchars(t), e)
        : {True{} == held(c) : Bool}}
      %Equal.sym(Bool, Http.blank(c), False{}, no_blank(c, yes)) :
        {Http.blanks.skip.step(_, c, t, _u => Http.blanks.skip(t))
          == SCon{c, t} : String}
      {==}

# a method is made of a token's characters
law all_token:
  for s: String
  for e: {True{} == Http.method.ok(s) : Bool}
  {True{} == Safe.tchars(s) : Bool}

def all_token(s, e):
  match s:
    case SNil{}:
      M1.eq.bit.absurd(&2, {True{} == Safe.tchars("") : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case SCon{+h, +t}:
      e

# when an `or` is False its first bit is
law no_first:
  for a: Bool
  for +b: Bool
  for e: {False{} == Bool.or(a, b) : Bool}
  {False{} == a : Bool}

def no_first(a, b, e):
  match a:
    case False{}:
      {==}
    case True{}:
      e

# and its second
law no_second:
  for a: Bool
  for +b: Bool
  for e: {False{} == Bool.or(a, b) : Bool}
  {False{} == b : Bool}

def no_second(a, b, e):
  match a:
    case False{}:
      e
    case True{}:
      M1.eq.bit.absurd(&2, {False{} == b : Bool}, e)

# so a token that is neither of the two names says no length
law unlengthy:
  for +name: String
  for +token: {True{} == Safe.tchars(name) : Bool}
  for +not_length: {False{} == Step.step.named(name, "content-length") : Bool}
  for +not_coding: {False{} == Step.step.named(name, "transfer-encoding")
    : Bool}
  {False{} == Next.next.lengthy(Http.blanks.skip(name)) : Bool}

def unlengthy(name, token, not_length, not_coding):
  %Equal.sym(String, Http.blanks.skip(name), name, skip_token(name, token)) :
    {False{} == Next.next.lengthy(_) : Bool}
  %N.lengthy_is(name) : {False{} == _ : Bool}
  %Equal.sym(Bool, N.name.after(Http.target.after("content-length", name)),
    Step.step.named(name, "content-length"),
    after_token("content-length", name, token)) :
    {False{} == Bool.or(_, N.name.after(
      Http.target.after("transfer-encoding", name))) : Bool}
  %Equal.sym(Bool, N.name.after(Http.target.after("transfer-encoding", name)),
    Step.step.named(name, "transfer-encoding"),
    after_token("transfer-encoding", name, token)) :
    {False{} == Bool.or(Step.step.named(name, "content-length"), _) : Bool}
  %not_length : {False{} == Bool.or(_,
    Step.step.named(name, "transfer-encoding")) : Bool}
  not_coding

# when a name is a token and no framing field's, it is a token
law a_token:
  for token: Bool
  for +framing: Bool
  for e: {True{} == Bool.and(token, Bool.not(framing)) : Bool}
  {True{} == token : Bool}

def a_token(token, framing, e):
  match token:
    case True{}:
      {==}
    case False{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))

# and no framing field's
law no_framing:
  for token: Bool
  for +framing: Bool
  for e: {True{} == Bool.and(token, Bool.not(framing)) : Bool}
  {False{} == framing : Bool}

def no_framing(token, framing, e):
  match token framing:
    case True{} False{}:
      {==}
    case True{} True{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case False{} _:
      M1.eq.bit.absurd(&2, {False{} == framing : Bool},
        Equal.sym(Bool, True{}, False{}, e))

# the fields there are once those of a length are gone
def plain(hs: List<&2, Http.Header>) -> Type:
  {hs == Step.step.own(hs) : List<&2, Http.Header>}
    & {[] == Next.next.values(hs, "content-length") : List<&2, String>}

# a field whose name says no length adds none
law unsaid:
  for said: Bool
  for +name: String
  for +value: String
  for +rest: List<&2, String>
  for +es: {said == String.eq(String.to_lower(Http.blanks.trim(name)),
    "content-length") : Bool}
  for +not: {False{} == Next.next.lengthy(Http.blanks.skip(name)) : Bool}
  for +e: {[] == rest : List<&2, String>}
  {[] == Next.next.value(said, value, rest) : List<&2, String>}

def unsaid(said, name, value, rest, es, not, e):
  match said:
    case False{}:
      e
    case True{}:
      +yes = N.says.length(name, Equal.sym(Bool,
        String.eq(String.to_lower(Http.blanks.trim(name)), "content-length"),
        True{}, Equal.sym(Bool, True{},
          String.eq(String.to_lower(Http.blanks.trim(name)), "content-length"),
          es)))
      M1.eq.bit.absurd(&2,
        {[] == Next.next.value(True{}, value, rest) : List<&2, String>},
        Equal.trans(Bool, False{}, Next.next.lengthy(Http.blanks.skip(name)),
          True{}, not, yes))

# so a field of such a name keeps the list plain
law kept:
  for +name: String
  for +value: String
  for +t: List<&2, Http.Header>
  for +not: {False{} == Next.next.lengthy(Http.blanks.skip(name)) : Bool}
  for ih: plain(t)
  plain(Http.H{name, value} <> t)

def kept(name, value, t, not, ih):
  (own, none) = ih
  (%not : {Http.H{name, value} <> t
      == Step.step.own.at(_, Http.H{name, value}, Step.step.own(t))
      : List<&2, Http.Header>}
    Equal.cong(List<&2, Http.Header>, List<&2, Http.Header>,
      r => Http.H{name, value} <> r, t, Step.step.own(t), own),
    unsaid(String.eq(String.to_lower(Http.blanks.trim(name)),
      "content-length"), name, value, Next.next.values(t, "content-length"),
      {==}, not, none))

# a field a hook may give keeps the list plain
law given:
  for may: Bool
  for +h: Http.Header
  for +rest: List<&2, Http.Header>
  for +e: {may == Step.step.may(h) : Bool}
  for ih: plain(rest)
  plain(Step.step.fields.at(may, h, rest))

def given(may, h, rest, e, ih):
  match may h:
    case False{} _:
      ih
    case True{} Http.H{+name, +value}:
      +token = {Http.method.ok(name) : Bool}
      +framing = {Step.step.framing(name) : Bool}
      +length = {Step.step.named(name, "content-length") : Bool}
      +conn = {Step.step.named(name, "connection") : Bool}
      +coding = {Step.step.named(name, "transfer-encoding") : Bool}
      +unframed = no_framing(token, framing, e)
      +others = no_second(length, Bool.or(conn, coding), unframed)
      kept(name, value, rest, unlengthy(name,
        all_token(name, a_token(token, framing, e)),
        no_first(length, Bool.or(conn, coding), unframed),
        no_second(conn, coding, others)), ih)

# every list a hook may give is plain
law plain_fields:
  for hs: List<&2, Http.Header>
  plain(Step.step.fields(hs))

def plain_fields(hs):
  match hs:
    case []:
      ({==}, {==})
    case +h <> +t:
      given(Step.step.may(h), h, Step.step.fields(t), {==}, plain_fields(t))

# a plain list says no length of its own
law says_none:
  for hs: List<&2, Http.Header>
  for p: plain(hs)
  {hs == Step.step.own(hs) : List<&2, Http.Header>}
    & {[] == Step.step.stated(hs) : List<&2, Http.Header>}

def says_none(hs, p):
  (own, none) = p
  (own, %none : {[] == Step.step.stated.of(_) : List<&2, Http.Header>}
    {==})

def Laws.hook_says_no_length(hs):
  says_none(Step.step.fields(hs), plain_fields(hs))
