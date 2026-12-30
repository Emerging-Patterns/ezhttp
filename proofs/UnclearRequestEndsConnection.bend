# proofs of laws/UnclearRequestEndsConnection.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/safe.bend as Safe
import ../laws/UnclearRequestEndsConnection.bend as Laws
import ./lemmas/QuickLines.bend as Walk
import ../src/step.bend as Step
import ../laws/HeaderLinesHaveNames.bend as Names
import ../laws/RequestLinesNotMisread.bend as Read
import ../laws/RequestsTakenInTurn.bend as TurnLaws
import ../laws/defs/HeadRefused.bend as R
import ../laws/defs/WhatFollows.bend as F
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
    Http.head.values(Http.head.rest(ls), "connection"))

def old(+ls: List<&2, String>) -> Bool:
  String.eq(Http.version.of(Http.first(ls)), "HTTP/1.0")

def Laws.none_ends(before, ls, after, e):
  +ok = Bool.and(asked(ls), Next.next.clear(before))
  %e : {Next.next.when(ok, old(ls), _u => _) == Next.Ends{} : Next.Next}
  when_none(ok, old(ls))

def Laws.unclear_ends(before, ls, after, e):
  +rest = Next.next.left(
    Http.head.values(Http.head.rest(ls), "transfer-encoding"),
    Http.head.values(Http.head.rest(ls), "content-length"), Next.next.most(),
    after)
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

def Laws.bare_lf(a, c, b, e):
  +text = {a ++ SCon{c, SCon{'\n', b}} : String}
  %Equal.sym(Bool, Next.next.lines.go(text, False{}, True{}),
    Next.next.lines(text, False{}), Walk.lines(text, False{})) :
    {_ == False{} : Bool}
  lines_bare(a, c, b, False{}, e)

# a request that is refused for its head ends its connection
law refused_ends:
  for fault: Maybe<&2, String>
  for +raw: String
  for +before: String
  for +body: String
  for +ec: {Http.Cut{before, body}
    == Http.ask.open(Http.divide(raw, "\r\n\r\n")) : Http.Cut}
  for +ef: {fault == Http.head.fault(before) : Maybe<&2, String>}
  for er: {R.refused(fault) == True{} : Bool}
  {F.next(Step.step.asked(raw)) == Next.Ends{} : Next.Next}

def refused_ends(fault, raw, before, body, ec, ef, er):
  match fault:
    case None{}:
      M1.eq.bit.absurd(&2, {F.next(Step.step.asked(raw)) == Next.Ends{}
        : Next.Next}, er)
    case Some{+why}:
      TurnLaws.bad_ends(raw, why, Equal.sym(Http.Request, Http.ask(raw),
        Http.Bad{why}, Equal.trans(Http.Request, Http.ask(raw),
          Http.ask.cut(Http.Cut{before, body}), Http.Bad{why},
          Equal.cong(Http.Cut, Http.Request, x => Http.ask.cut(x),
            Http.ask.open(Http.divide(raw, "\r\n\r\n")), Http.Cut{before, body},
            Equal.sym(Http.Cut, Http.Cut{before, body},
              Http.ask.open(Http.divide(raw, "\r\n\r\n")), ec)),
          Read.fault_bad(before, body, why, ef))))

def Laws.unnamed_ends(raw, before, body, start, ls, ec, el, e):
  refused_ends(Http.head.fault(before), raw, before, body, ec, {==},
    Read.fault_lines(before, start <> ls, el,
      Equal.cong(Maybe<&2, String>, Bool, m => R.refused(m),
        Http.head.fault.lines(start <> ls),
        Some{"a header line is not a name, a colon and a value"},
        Names.unnamed_refused(start, ls, e))))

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
