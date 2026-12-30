# proofs of laws/HeaderLinesHaveNames.bend
import Base
import ../src/http.bend as Http
import ../src/safe.bend as Safe
import ../laws/HeaderLinesHaveNames.bend as Laws
import ../laws/defs/CharacterAbsent.bend as Absent
import ./lemmas/BaseEqualities.bend as M1

def Laws.unnamed_refused(start, ls, e):
  Equal.cong(Bool, Maybe<&2, String>, b => Http.fault.or(Http.fault.when(b,
    "a header line is not a name, a colon and a value"),
    _u => Http.fault.or(Http.host.fault(Http.version.of(start),
      Http.head.values(ls, "host")),
      _v => Http.head.fault.more(String.split(start, ' '),
        Http.version.of(start), ls))),
    Http.head.unnamed(ls), True{}, e)

# --- which lines there are ---

law or_true:
  for a: Bool
  {Bool.or(a, True{}) == True{} : Bool}

def or_true(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.unnamed_found(before, line, after, e):
  match before:
    case []:
      Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), Http.head.unnamed(after)),
        Http.line.named(line), False{}, e)
    case +h <> +t:
      +this = Bool.not(Http.line.named(h))
      +rest = Http.head.unnamed(List.append(&2, String, t, line <> after))
      Equal.trans(Bool, Bool.or(this, rest), Bool.or(this, True{}), True{},
        Equal.cong(Bool, Bool, b => Bool.or(this, b), rest, True{},
          Laws.unnamed_found(t, line, after, e)),
        or_true(this))

def Laws.named_passed(line, ls, e):
  Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), Http.head.unnamed(ls)),
    Http.line.named(line), True{}, e)

# --- a token's characters, read quickly ---

# a letter that is found first is found all the same
law quick_cases:
  for digit: Bool
  for capital: Bool
  for small: Bool
  for +mark: Bool
  {Safe.any.step(small, _u => Safe.any.step(Bool.or(digit, Bool.or(capital,
    small)), _v => mark))
    == Bool.or(Bool.or(digit, Bool.or(capital, small)), mark) : Bool}

def quick_cases(digit, capital, small, mark):
  match digit capital small:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

law quick_same:
  for +cp: U32
  {Safe.tchar.quick(cp) == Safe.tchar(cp) : Bool}

def quick_same(cp):
  quick_cases(Bool.and(U32.is_le(48, cp), U32.is_le(cp, 57)),
    Bool.and(U32.is_le(65, cp), U32.is_le(cp, 90)), Safe.small(cp),
    Safe.mark(cp))

# --- which have a name ---

# past characters of a token, to the colon
law walk_token:
  for +name: String
  for +value: String
  for +e: {Safe.tchars(name) == True{} : Bool}
  {Http.name.walk(name ++ SCon{':', value}, True{}) == True{} : Bool}

# one character of it
law walk_char:
  for ok: Bool
  for +colon: Bool
  for +some: Bool
  for +rest: Bool
  for +more: Bool
  for +e: {Safe.all.step(ok, _u => more) == True{} : Bool}
  for go: @m: {more == True{} : Bool} -> {rest == True{} : Bool}
  {Http.name.walk.step(ok, colon, some, _u => rest) == True{} : Bool}

def walk_char(ok, colon, some, rest, more, e, go):
  match ok:
    case True{}:
      go(e)
    case False{}:
      M1.eq.bit.absurd(&2, {Bool.and(colon, some) == True{} : Bool}, e)

def walk_token(name, value, e):
  match name:
    case SNil{}:
      {==}
    case SCon{Chr{+cp}, +t}:
      %Equal.sym(Bool, Safe.tchar.quick(cp), Safe.tchar(cp), quick_same(cp)) :
        {Http.name.walk.step(_, U32.is_eq(cp, 58), True{},
          _u => Http.name.walk(t ++ SCon{':', value}, True{})) == True{} : Bool}
      walk_char(Safe.tchar(cp), U32.is_eq(cp, 58), True{},
        Http.name.walk(t ++ SCon{':', value}, True{}), Safe.tchars(t), e,
        m => walk_token(t, value, m))

def Laws.token_named(name, value, e):
  match name:
    case SNil{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, e)
    case SCon{Chr{+cp}, +t}:
      %Equal.sym(Bool, Safe.tchar.quick(cp), Safe.tchar(cp), quick_same(cp)) :
        {Http.name.walk.step(_, U32.is_eq(cp, 58), False{},
          _u => Http.name.walk(t ++ SCon{':', value}, True{})) == True{} : Bool}
      walk_char(Safe.tchar(cp), U32.is_eq(cp, 58), False{},
        Http.name.walk(t ++ SCon{':', value}, True{}), Safe.tchars(t),
        M1.eq.and.right(Safe.word(SCon{Chr{cp}, t}),
          Safe.tchars(SCon{Chr{cp}, t}), e),
        m => walk_token(t, value, m))

# --- and which have none ---

# a character that is no colon ends the walk, or it goes on
law walk_past:
  for ok: Bool
  for +colon: Bool
  for +some: Bool
  for +rest: Bool
  for +ek: {colon == False{} : Bool}
  for +er: {rest == False{} : Bool}
  {Http.name.walk.step(ok, colon, some, _u => rest) == False{} : Bool}

def walk_past(ok, colon, some, rest, ek, er):
  match ok:
    case True{}:
      er
    case False{}:
      Equal.cong(Bool, Bool, b => Bool.and(b, some), colon, False{}, ek)

# a character that is in no token, and is no colon
law walk_ends:
  for +cp: U32
  for +after: String
  for +some: Bool
  for +ec: {Safe.tchar(cp) == False{} : Bool}
  for +ek: {Char.is_eq(Chr{cp}, ':') == False{} : Bool}
  {Http.name.walk(SCon{Chr{cp}, after}, some) == False{} : Bool}

def walk_ends(cp, after, some, ec, ek):
  %Equal.sym(Bool, Safe.tchar.quick(cp), False{}, Equal.trans(Bool,
    Safe.tchar.quick(cp), Safe.tchar(cp), False{}, quick_same(cp), ec)) :
    {Http.name.walk.step(_, U32.is_eq(cp, 58), some,
      _u => Http.name.walk(after, True{})) == False{} : Bool}
  Equal.cong(Bool, Bool, b => Bool.and(b, some), U32.is_eq(cp, 58), False{}, ek)

# wherever it is before the first colon
law walk_char_none:
  for +before: String
  for +cp: U32
  for +after: String
  for +some: Bool
  for +e: {Absent.avoids(before, ':') == True{} : Bool}
  for +ec: {Safe.tchar(cp) == False{} : Bool}
  for +ek: {Char.is_eq(Chr{cp}, ':') == False{} : Bool}
  {Http.name.walk(before ++ SCon{Chr{cp}, after}, some) == False{} : Bool}

def walk_char_none(before, cp, after, some, e, ec, ek):
  match before:
    case SNil{}:
      walk_ends(cp, after, some, ec, ek)
    case SCon{Chr{+h}, +t}:
      +here = Bool.not(Char.is_eq(Chr{h}, ':'))
      walk_past(Safe.tchar.quick(h), U32.is_eq(h, 58), some,
        Http.name.walk(t ++ SCon{Chr{cp}, after}, True{}),
        M1.eq.not.true(U32.is_eq(h, 58),
          M1.eq.and.left(here, Absent.avoids(t, ':'), e)),
        walk_char_none(t, cp, after, True{},
          M1.eq.and.right(here, Absent.avoids(t, ':'), e), ec, ek))

# with no colon there is no end to the name
law walk_bare:
  for +line: String
  for +some: Bool
  for +e: {Absent.avoids(line, ':') == True{} : Bool}
  {Http.name.walk(line, some) == False{} : Bool}

def walk_bare(line, some, e):
  match line:
    case SNil{}:
      {==}
    case SCon{Chr{+h}, +t}:
      +here = Bool.not(Char.is_eq(Chr{h}, ':'))
      walk_past(Safe.tchar.quick(h), U32.is_eq(h, 58), some, Http.name.walk(t, True{}),
        M1.eq.not.true(U32.is_eq(h, 58),
          M1.eq.and.left(here, Absent.avoids(t, ':'), e)),
        walk_bare(t, True{}, M1.eq.and.right(here, Absent.avoids(t, ':'), e)))

def Laws.char_unnamed(before, cp, after, e, ec, ek):
  walk_char_none(before, cp, after, False{}, e, ec, ek)

def Laws.empty_unnamed(_value):
  {==}

def Laws.bare_unnamed(line, e):
  walk_bare(line, False{}, e)
