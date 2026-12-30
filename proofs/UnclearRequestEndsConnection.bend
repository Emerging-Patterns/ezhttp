# proofs of laws/UnclearRequestEndsConnection.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/safe.bend as Safe
import ../laws/UnclearRequestEndsConnection.bend as Laws
import ../laws/defs/CharacterAbsent.bend as D
import ./RequestsTakenInTurn.bend as Turn
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/ChunksSettled.bend as Settled

law step_false:
  for ok: Bool
  {Safe.all.step(ok, _u => False{}) == False{} : Bool}

def step_false(ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# --- what ends a connection ---

law when_none:
  for ok: Bool
  for +old: Bool
  {Next.next.when(ok, old, _u => None{}) == Next.Ends{} : Next.Next}

def when_none(ok, old):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# whether a request's own words leave its connection open, and whether it is
# HTTP/1.0
def asked(+ls: List<&2, String>) -> Bool:
  Next.next.asked(Http.version.of(Http.first(ls)),
    Http.head.values(ls, "connection"))

def old(+ls: List<&2, String>) -> Bool:
  String.eq(Http.version.of(Http.first(ls)), "HTTP/1.0")

def Laws.none_ends(before, ls, after, e):
  +ok = Bool.and(asked(ls), Next.next.clear(before, ls))
  %e : {Next.next.when(ok, old(ls), _u => _) == Next.Ends{} : Next.Next}
  when_none(ok, old(ls))

def Laws.unclear_ends(before, ls, after, e):
  +rest = Next.next.left(Http.head.values(ls, "transfer-encoding"),
    Http.head.values(ls, "content-length"), Next.next.most(), after)
  %e : {Next.next.when(Bool.and(asked(ls), _), old(ls), _u => rest)
    == Next.Ends{} : Next.Next}
  Equal.cong(Bool, Next.Next, x => Next.next.when(x, old(ls), _u => rest),
    Bool.and(asked(ls), False{}), False{}, Settled.and_false(asked(ls)))

# --- the head's lines ---

law lines_bare:
  for a: String
  for +c: Char
  for +b: String
  for cr: Bool
  for +e: {False{} == Char.is_eq(c, '\r') : Bool}
  {Next.next.lines(a ++ SCon{c, SCon{'\n', b}}, cr) == False{} : Bool}

def lines_bare(a, c, b, cr, e):
  match a:
    case SNil{}:
      +ok = Bool.or(cr, Bool.not(Char.is_eq(c, '\n')))
      %e : {Safe.all.step(ok, _u => Next.next.lines(SCon{'\n', b}, _))
        == False{} : Bool}
      step_false(ok)
    case SCon{+h, +t}:
      +ok = Bool.or(cr, Bool.not(Char.is_eq(h, '\n')))
      +more = {t ++ SCon{c, SCon{'\n', b}} : String}
      %Equal.sym(Bool, Next.next.lines(more, Char.is_eq(h, '\r')), False{},
        lines_bare(t, c, b, Char.is_eq(h, '\r'), e))
        : {Safe.all.step(ok, _u => _) == False{} : Bool}
      step_false(ok)

def Laws.bare_lf(a, c, b, ls, e):
  match ls:
    case []:
      {==}
    case start <> +t:
      %Equal.sym(Bool, Next.next.lines(a ++ SCon{c, SCon{'\n', b}}, False{}),
        False{}, lines_bare(a, c, b, False{}, e))
        : {Safe.all.step(_, _u => Next.next.fields(t)) == False{} : Bool}
      {==}

law fields_not:
  for ls: List<&2, String>
  for +line: String
  for +more: List<&2, String>
  for +e: {False{} == Next.next.field(line, False{}) : Bool}
  {Next.next.fields(List.append(&2, String, ls, line <> more)) == False{}
    : Bool}

def fields_not(ls, line, more, e):
  match ls:
    case []:
      %e : {Safe.all.step(_, _u => Next.next.fields(more)) == False{} : Bool}
      {==}
    case +h <> +t:
      +ok = Next.next.field(h, False{})
      %Equal.sym(Bool,
        Next.next.fields(List.append(&2, String, t, line <> more)), False{},
        fields_not(t, line, more, e))
        : {Safe.all.step(ok, _u => _) == False{} : Bool}
      step_false(ok)

def Laws.not_field(before, start, ls, line, more, e):
  +ok = Next.next.lines(before, False{})
  %Equal.sym(Bool, Next.next.fields(List.append(&2, String, ls, line <> more)),
    False{}, fields_not(ls, line, more, e))
    : {Safe.all.step(ok, _u => _) == False{} : Bool}
  step_false(ok)

# --- one field line ---

# past a character that is no colon, the rest of the line decides
law field_past:
  for +h: Char
  for +t: String
  for +named: Bool
  for +colon: {Char.is_eq(h, ':') == False{} : Bool}
  for +e: {Next.next.field(t, True{}) == False{} : Bool}
  {Next.next.field(SCon{h, t}, named) == False{} : Bool}

def field_past(h, t, named, colon, e):
  %Equal.sym(Bool, Char.is_eq(h, ':'), False{}, colon)
    : {Next.next.field.step(_, h, named, _u => Next.next.field(t, True{}))
      == False{} : Bool}
  %Equal.sym(Bool, Next.next.field(t, True{}), False{}, e)
    : {Safe.all.step(Next.next.tchar(h), _u => _) == False{} : Bool}
  step_false(Next.next.tchar(h))

law first_not:
  for +h: Char
  for +t: String
  for +e: {True{} == D.avoids(SCon{h, t}, ':') : Bool}
  {Char.is_eq(h, ':') == False{} : Bool}

def first_not(h, t, e):
  +hit = Char.is_eq(h, ':')
  M1.eq.not.true(hit, M1.eq.and.left(Bool.not(hit), D.avoids(t, ':'),
    Equal.sym(Bool, True{}, Bool.and(Bool.not(hit), D.avoids(t, ':')), e)))

law rest_not:
  for +h: Char
  for +t: String
  for +e: {True{} == D.avoids(SCon{h, t}, ':') : Bool}
  {True{} == D.avoids(t, ':') : Bool}

def rest_not(h, t, e):
  +hit = Char.is_eq(h, ':')
  Equal.sym(Bool, D.avoids(t, ':'), True{},
    M1.eq.and.right(Bool.not(hit), D.avoids(t, ':'),
      Equal.sym(Bool, True{}, Bool.and(Bool.not(hit), D.avoids(t, ':')), e)))

def Laws.field_colon(line, named, e):
  match line:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      field_past(h, t, named, first_not(h, t, e),
        Laws.field_colon(t, True{}, rest_not(h, t, e)))

def Laws.field_named(rest):
  {==}

def Laws.field_token(name, c, rest, named, e, f, g):
  match name:
    case SNil{}:
      %f : {Next.next.field.step(_, c, named, _u => Next.next.field(rest,
        True{})) == False{} : Bool}
      %g : {Safe.all.step(_, _u => Next.next.field(rest, True{})) == False{}
        : Bool}
      {==}
    case SCon{+h, +t}:
      field_past(h, t ++ SCon{c, rest}, named, first_not(h, t, e),
        Laws.field_token(t, c, rest, True{}, rest_not(h, t, e), f, g))

# --- the framing fields ---

def Laws.two_lengths(codings, n, m, ms, most, after):
  match codings:
    case []:
      {==}
    case +c <> cs:
      match cs:
        case []:
          {==}
        case d <> ds:
          {==}

def Laws.length_and_coding(c, cs, n, ns, most, after):
  match cs:
    case []:
      {==}
    case d <> ds:
      {==}

def Laws.two_codings(c, d, ds, lens, most, after):
  {==}

law coded_not:
  for te: Http.Coding
  for most: Nat
  for after: String
  {Next.next.coded(te, False{}, most, after) == None{} : Maybe<&2, String>}

def coded_not(te, most, after):
  match te:
    case Http.NoCoding{}:
      {==}
    case Http.ByChunks{}:
      {==}
    case Http.OtherCoding{}:
      {==}

def Laws.other_coding(c, most, after, e):
  %e : {Next.next.coded(Http.coding.read([c]), _, most, after) == None{}
    : Maybe<&2, String>}
  coded_not(Http.coding.read([c]), most, after)

# --- a chunked body ---

def Laws.size_alone(size, after, more, e):
  %e : {Next.next.size(_, size, after, x => more(x)) == None{}
    : Maybe<&2, String>}
  {==}

law rest_false:
  for token: String
  {Http.hex.rest(token, False{}) == False{} : Bool}

def rest_false(token):
  match token:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

law hex_bad:
  for a: String
  for good: Bool
  for +c: Char
  for +b: String
  for +e: {False{} == Http.hex.digit(c) : Bool}
  {Http.hex.rest(a ++ SCon{c, b}, good) == False{} : Bool}

def hex_bad(a, good, c, b, e):
  match a good:
    case SNil{} False{}:
      {==}
    case SCon{h, t} False{}:
      {==}
    case SNil{} True{}:
      %e : {Http.hex.rest(b, _) == False{} : Bool}
      rest_false(b)
    case SCon{+h, +t} True{}:
      hex_bad(t, Http.hex.digit(h), c, b, e)

law digits_bad:
  for a: String
  for +c: Char
  for +b: String
  for +e: {False{} == Http.hex.digit(c) : Bool}
  {Http.hex.digits(a ++ SCon{c, b}) == False{} : Bool}

def digits_bad(a, c, b, e):
  match a:
    case SNil{}:
      %e : {Http.hex.rest(b, _) == False{} : Bool}
      rest_false(b)
    case SCon{+h, +t}:
      hex_bad(t, Http.hex.digit(h), c, b, e)

def Laws.size_digits(a, c, b, e):
  +line = {a ++ SCon{c, b} : String}
  Equal.cong(Bool, Bool,
    x => Bool.and(x, Http.hex.well(Http.chunks.token(line))),
    Http.hex.digits(line), False{}, digits_bad(a, c, b, e))

def Laws.chunk_torn(size, n, data, after, more, ep, en, ed, e):
  %ep : {Next.next.size(_, size, data ++ after, x => more(x)) == None{}
    : Maybe<&2, String>}
  %en : {Next.next.chunk(_, data ++ after, x => more(x)) == None{}
    : Maybe<&2, String>}
  %Equal.sym(Nat, 1n+n, String.length(data), ed)
    : {Next.next.then(Next.next.then(Next.next.skip(_, data ++ after),
      x => Next.next.line(x)), x => more(x)) == None{} : Maybe<&2, String>}
  %Equal.sym(Maybe<&2, String>, Next.next.skip(String.length(data),
    data ++ after), Some{after}, Turn.skip_app(data, after))
    : {Next.next.then(Next.next.then(_, x => Next.next.line(x)), x => more(x))
      == None{} : Maybe<&2, String>}
  %e : {Next.next.then(Next.next.crlf(after, _), x => more(x)) == None{}
    : Maybe<&2, String>}
  {==}

def Laws.last_trailed(size, after, more, ep, en, e):
  %ep : {Next.next.size(_, size, after, x => more(x)) == None{}
    : Maybe<&2, String>}
  %en : {Next.next.chunk(_, after, x => more(x)) == None{} : Maybe<&2, String>}
  %e : {Next.next.crlf(after, _) == None{} : Maybe<&2, String>}
  {==}
