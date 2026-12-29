# proofs of laws/RequestLinesNotMisread.bend
import Base
import ../src/http.bend as Http
import ../laws/RequestLinesNotMisread.bend as Laws
import ../laws/defs/CharacterAbsent.bend as Absent
import ../laws/defs/HeadRefused.bend as R
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/HeadRefusals.bend as Ref

# --- a head refused for its text ---

# a search that finds something further on has found something
law search_true:
  for found: Bool
  for +rest: Bool
  for e: {rest == True{} : Bool}
  {Http.search.step(found, _u => rest) == True{} : Bool}

def search_true(found, rest, e):
  match found:
    case True{}:
      {==}
    case False{}:
      e

# a search that finds nothing here goes on
law search_on:
  for found: Bool
  for +rest: Bool
  for e: {found == False{} : Bool}
  {Http.search.step(found, _u => rest) == rest : Bool}

def search_on(found, rest, e):
  Equal.cong(Bool, Bool, b => Http.search.step(b, _u => rest), found, False{}, e)

law or_true:
  for a: Bool
  {Bool.or(a, True{}) == True{} : Bool}

def or_true(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# what is stray at the end of a text is stray in it
law stray_after:
  for a: String
  for +x: String
  for +cr: Bool
  for e: @k: Bool -> {Http.head.stray(x, k) == True{} : Bool}
  {Http.head.stray(a ++ x, cr) == True{} : Bool}

def stray_after(a, x, cr, e):
  match a:
    case SNil{}:
      e(cr)
    case SCon{+h, +t}:
      search_true(Bool.or(Char.is_eq(h, Chr{0}),
        Bool.and(cr, Bool.not(Char.is_eq(h, '\n')))),
        Http.head.stray(t ++ x, Char.is_eq(h, '\r')),
        stray_after(t, x, Char.is_eq(h, '\r'), e))

# a stray character refuses the head
law refused_stray:
  for +before: String
  for e: {Http.head.stray(before, False{}) == True{} : Bool}
  {R.refused(Http.head.fault(before)) == True{} : Bool}

def refused_stray(before, e):
  %Equal.sym(Bool, Http.head.stray(before, False{}), True{}, e)
    : {R.refused(Http.fault.or(Http.fault.when(_,
      "the request head has a CR without an LF, or a NUL"),
      _u => Http.fault.or(Http.fault.when(Http.head.folded(before, False{}),
        "a header line starts with whitespace"),
        _v => Http.head.fault.lines(String.lines(before))))) == True{} : Bool}
  {==}

# after a CR, a character that is no LF
law cr_then:
  for +c: Char
  for +b: String
  for e: {False{} == Char.is_eq(c, '\n') : Bool}
  {Http.head.stray(SCon{c, b}, True{}) == True{} : Bool}

def cr_then(c, b, e):
  %e : {Http.search.step(Bool.or(Char.is_eq(c, Chr{0}), Bool.not(_)),
    _u => Http.head.stray(b, Char.is_eq(c, '\r'))) == True{} : Bool}
  Equal.cong(Bool, Bool, f => Http.search.step(f,
    _u => Http.head.stray(b, Char.is_eq(c, '\r'))),
    Bool.or(Char.is_eq(c, Chr{0}), True{}), True{},
    or_true(Char.is_eq(c, Chr{0})))

def Laws.stray_cr(a, c, b, e):
  +E = cr_then(c, b, e)
  refused_stray(a ++ SCon{'\r', SCon{c, b}},
    stray_after(a, SCon{'\r', SCon{c, b}}, False{},
      k => search_true(Bool.and(k, True{}), Http.head.stray(SCon{c, b}, True{}),
        E)))

def Laws.stray_cr_end(a):
  refused_stray(a ++ "\r", stray_after(a, "\r", False{},
    k => search_true(Bool.and(k, True{}), True{}, {==})))

def Laws.stray_nul(a, b):
  refused_stray(a ++ SCon{Chr{0}, b},
    stray_after(a, SCon{Chr{0}, b}, False{}, _k => {==}))

# a line that starts with a blank is found wherever it is
law folded_after:
  for a: String
  for +c: Char
  for +b: String
  for +first: Bool
  for +e: {True{} == Bool.or(Char.is_eq(c, ' '), Char.is_eq(c, '\t')) : Bool}
  {Http.head.folded(a ++ SCon{'\n', SCon{c, b}}, first) == True{} : Bool}

def folded_after(a, c, b, first, e):
  match a:
    case SNil{}:
      search_true(Bool.and(first, False{}),
        Http.head.folded(SCon{c, b}, True{}),
        Equal.cong(Bool, Bool, f => Http.search.step(f,
          _u => Http.head.folded(b, Char.is_eq(c, '\n'))), Http.blank(c),
          True{}, Equal.sym(Bool, True{}, Http.blank(c), e)))
    case SCon{+h, +t}:
      search_true(Bool.and(first, Http.blank(h)),
        Http.head.folded(t ++ SCon{'\n', SCon{c, b}}, Char.is_eq(h, '\n')),
        folded_after(t, c, b, Char.is_eq(h, '\n'), e))

def Laws.line_blank(a, c, b, e):
  +before = a ++ SCon{'\n', SCon{c, b}}
  +rest = Http.fault.or(Http.fault.when(Http.head.folded(before, False{}),
    "a header line starts with whitespace"),
    _v => Http.head.fault.lines(String.lines(before)))
  Ref.refused_or(Http.fault.when(Http.head.stray(before, False{}),
    "the request head has a CR without an LF, or a NUL"), rest,
    Equal.cong(Bool, Bool, f => R.refused(Http.fault.or(Http.fault.when(f,
      "a header line starts with whitespace"),
      _v => Http.head.fault.lines(String.lines(before)))),
      Http.head.folded(before, False{}), True{},
      folded_after(a, c, b, False{}, e)))

# --- a text with nothing to refuse ---

# past a character that is neither a CR nor a NUL, after no CR
law stray_next:
  for +h: Char
  for +x: String
  for er: {Bool.not(Char.is_eq(h, '\r')) == True{} : Bool}
  for en: {Bool.not(Char.is_eq(h, Chr{0})) == True{} : Bool}
  {Http.head.stray(SCon{h, x}, False{}) == Http.head.stray(x, False{}) : Bool}

def stray_next(h, x, er, en):
  %Equal.sym(Bool, Char.is_eq(h, Chr{0}), False{},
    M1.eq.not.true(Char.is_eq(h, Chr{0}), en))
    : {Http.search.step(Bool.or(_, False{}),
      _u => Http.head.stray(x, Char.is_eq(h, '\r')))
      == Http.head.stray(x, False{}) : Bool}
  Equal.cong(Bool, Bool, f => Http.head.stray(x, f), Char.is_eq(h, '\r'),
    False{}, M1.eq.not.true(Char.is_eq(h, '\r'), er))

# what a character's absence says of a text's first character, and of the rest
law first_not:
  for +h: Char
  for +t: String
  for +c: Char
  for e: {True{} == Absent.avoids(SCon{h, t}, c) : Bool}
  {Bool.not(Char.is_eq(h, c)) == True{} : Bool}

def first_not(h, t, c, e):
  M1.eq.and.left(Bool.not(Char.is_eq(h, c)), Absent.avoids(t, c),
    Equal.sym(Bool, True{}, Absent.avoids(SCon{h, t}, c), e))

law rest_not:
  for +h: Char
  for +t: String
  for +c: Char
  for e: {True{} == Absent.avoids(SCon{h, t}, c) : Bool}
  {True{} == Absent.avoids(t, c) : Bool}

def rest_not(h, t, c, e):
  Equal.sym(Bool, Absent.avoids(t, c), True{},
    M1.eq.and.right(Bool.not(Char.is_eq(h, c)), Absent.avoids(t, c),
      Equal.sym(Bool, True{}, Absent.avoids(SCon{h, t}, c), e)))

# a text with neither is passed over
law stray_past:
  for line: String
  for +x: String
  for +er: {True{} == Absent.avoids(line, '\r') : Bool}
  for +en: {True{} == Absent.avoids(line, Chr{0}) : Bool}
  {Http.head.stray(line ++ x, False{}) == Http.head.stray(x, False{}) : Bool}

def stray_past(line, x, er, en):
  match line:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(Bool, Http.head.stray(SCon{h, t ++ x}, False{}),
        Http.head.stray(t ++ x, False{}), Http.head.stray(x, False{}),
        stray_next(h, t ++ x, first_not(h, t, '\r', er),
          first_not(h, t, Chr{0}, en)),
        stray_past(t, x, rest_not(h, t, '\r', er), rest_not(h, t, Chr{0}, en)))

def Laws.stray_line(line, rest, er, en):
  stray_past(line, "\r\n" ++ rest, er, en)

def Laws.stray_last(line, er, en):
  match line:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(Bool, Http.head.stray(SCon{h, t}, False{}),
        Http.head.stray(t, False{}), False{},
        stray_next(h, t, first_not(h, t, '\r', er), first_not(h, t, Chr{0}, en)),
        Laws.stray_last(t, rest_not(h, t, '\r', er), rest_not(h, t, Chr{0}, en)))

def Laws.folded_line(line, rest, e):
  match line:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(Bool,
        Http.head.folded(t ++ SCon{'\n', rest}, Char.is_eq(h, '\n')),
        Http.head.folded(t ++ SCon{'\n', rest}, False{}),
        Http.head.folded(rest, True{}),
        Equal.cong(Bool, Bool, f => Http.head.folded(t ++ SCon{'\n', rest}, f),
          Char.is_eq(h, '\n'), False{},
          M1.eq.not.true(Char.is_eq(h, '\n'), first_not(h, t, '\n', e))),
        Laws.folded_line(t, rest, rest_not(h, t, '\n', e)))

def Laws.folded_start(c, t, e):
  %e : {Http.search.step(_, _u => Http.head.folded(t, Char.is_eq(c, '\n')))
    == Http.head.folded(t, Char.is_eq(c, '\n')) : Bool}
  {==}

def Laws.folded_last(line, e):
  match line:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(Bool, Http.head.folded(t, Char.is_eq(h, '\n')),
        Http.head.folded(t, False{}), False{},
        Equal.cong(Bool, Bool, f => Http.head.folded(t, f),
          Char.is_eq(h, '\n'), False{},
          M1.eq.not.true(Char.is_eq(h, '\n'), first_not(h, t, '\n', e))),
        Laws.folded_last(t, rest_not(h, t, '\n', e)))

def Laws.fault_none(before, es, ef):
  %es : {Http.fault.or(Http.fault.when(_,
    "the request head has a CR without an LF, or a NUL"),
    _u => Http.fault.or(Http.fault.when(Http.head.folded(before, False{}),
      "a header line starts with whitespace"),
      _v => Http.head.fault.lines(String.lines(before))))
    == Http.head.fault.lines(String.lines(before)) : Maybe<&2, String>}
  %ef : {Http.fault.or(Http.fault.when(_,
    "a header line starts with whitespace"),
    _v => Http.head.fault.lines(String.lines(before)))
    == Http.head.fault.lines(String.lines(before)) : Maybe<&2, String>}
  {==}

def Laws.fault_lines(before, ls, el, e):
  +F = Http.head.fault.lines(String.lines(before))
  Ref.refused_or(Http.fault.when(Http.head.stray(before, False{}),
    "the request head has a CR without an LF, or a NUL"),
    Http.fault.or(Http.fault.when(Http.head.folded(before, False{}),
      "a header line starts with whitespace"), _v => F),
    Ref.refused_or(Http.fault.when(Http.head.folded(before, False{}),
      "a header line starts with whitespace"), F,
      Equal.trans(Bool, R.refused(F), R.refused(Http.head.fault.lines(ls)),
        True{},
        Equal.cong(List<&2, String>, Bool,
          x => R.refused(Http.head.fault.lines(x)), String.lines(before), ls,
          Equal.sym(List<&2, String>, ls, String.lines(before), el)), e)))

# --- what becomes of the request ---

def Laws.fault_bad(before, body, why, e):
  %e : {Http.ask.sound(_, String.lines(before), body) == Http.Bad{why}
    : Http.Request}
  {==}

def Laws.fault_read(before, body, start, ls, el, e):
  %e : {Http.ask.sound(_, String.lines(before), body)
    == Http.ask.parts(String.split(start, ' '), start <> ls, body)
    : Http.Request}
  %el : {Http.ask.head(_, body)
    == Http.ask.parts(String.split(start, ' '), start <> ls, body)
    : Http.Request}
  {==}
