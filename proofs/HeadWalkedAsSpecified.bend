# proofs of laws/HeadWalkedAsSpecified.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/safe.bend as Safe
import ../laws/HeadWalkedAsSpecified.bend as Laws
import ./lemmas/QuickLines.bend as Walk

# whether one character is found, the walk agreeing on the rest
law stray_on:
  for t: String
  for +cr: Bool
  for found: Bool
  for +e: {Http.head.stray.go(t, cr, False{}) == Http.head.stray(t, cr) : Bool}
  {Http.head.stray.go(t, cr, found)
    == Http.search.step(found, _u => Http.head.stray(t, cr)) : Bool}

def stray_on(t, cr, found, e):
  match t found:
    case _ False{}:
      e
    case SNil{} True{}:
      {==}
    case SCon{Chr{_}, _} True{}:
      {==}

def Laws.stray(s, cr):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      stray_on(t, U32.is_eq(c, 13),
        Bool.or(U32.is_eq(c, 0), Bool.and(cr, U32.is_ne(c, 10))),
        Laws.stray(t, U32.is_eq(c, 13)))

law folded_on:
  for t: String
  for +first: Bool
  for found: Bool
  for +e: {Http.head.folded.go(t, first, False{})
    == Http.head.folded(t, first) : Bool}
  {Http.head.folded.go(t, first, found)
    == Http.search.step(found, _u => Http.head.folded(t, first)) : Bool}

def folded_on(t, first, found, e):
  match t found:
    case _ False{}:
      e
    case SNil{} True{}:
      {==}
    case SCon{Chr{_}, _} True{}:
      {==}

def Laws.folded(s, first):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      folded_on(t, U32.is_eq(c, 10),
        Bool.and(first, Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9))),
        Laws.folded(t, U32.is_eq(c, 10)))

# whether a name may hold this character, the walk agreeing on the rest
law walk_on:
  for t: String
  for more: Bool
  for +ok: Bool
  for +e: {Http.name.walk.go(t, True{}, True{}, ok)
    == Http.name.walk(t, True{}) : Bool}
  {Http.name.walk.go(t, True{}, more, ok)
    == Http.name.walk.step(more, True{}, ok, _u => Http.name.walk(t, True{}))
    : Bool}

def walk_on(t, more, ok, e):
  match t more:
    case _ True{}:
      e
    case SNil{} False{}:
      {==}
    case SCon{Chr{_}, _} False{}:
      {==}

# the same, with the colon and whether there is a name apart
law walk_step:
  for t: String
  for more: Bool
  for +colon: Bool
  for +some: Bool
  for +e: {Http.name.walk.go(t, True{}, True{}, Bool.and(colon, some))
    == Http.name.walk(t, True{}) : Bool}
  {Http.name.walk.go(t, True{}, more, Bool.and(colon, some))
    == Http.name.walk.step(more, colon, some, _u => Http.name.walk(t, True{}))
    : Bool}

def walk_step(t, more, colon, some, e):
  match t more:
    case _ True{}:
      e
    case SNil{} False{}:
      {==}
    case SCon{Chr{_}, _} False{}:
      {==}

law walk:
  for s: String
  for +some: Bool
  for ok: Bool
  {Http.name.walk.go(s, some, True{}, ok) == Http.name.walk(s, some) : Bool}

def walk(s, some, ok):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+cp}, +t}:
      walk_step(t, Safe.tchar.quick(cp), U32.is_eq(cp, 58), some,
        walk(t, True{}, Bool.and(U32.is_eq(cp, 58), some)))

def Laws.named(line):
  walk(line, False{}, False{})

def Laws.unnamed(ls):
  match ls:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(Bool, Http.line.named.quick(h), Http.line.named(h),
        Laws.named(h)) :
        {Bool.or(Bool.not(_), Http.head.unnamed.quick(t))
          == Http.head.unnamed(h <> t) : Bool}
      %Equal.sym(Bool, Http.head.unnamed.quick(t), Http.head.unnamed(t),
        Laws.unnamed(t)) :
        {Bool.or(Bool.not(Http.line.named(h)), _)
          == Http.head.unnamed(h <> t) : Bool}
      {==}

# the lines' checks, the names walked
law lines_fault:
  for ls: List<&2, String>
  {Http.head.fault.lines.quick(ls) == Http.head.fault.lines(ls)
    : Maybe<&2, String>}

def lines_fault(ls):
  match ls:
    case []:
      {==}
    case +start <> +t:
      +words = String.split(start, ' ')
      +version = Http.first(String.split(Http.third(words), '\r'))
      %Equal.sym(Bool, Http.head.unnamed.quick(t), Http.head.unnamed(t),
        Laws.unnamed(t)) :
        {Http.fault.or(Http.fault.when(_,
          "a header line is not a name, a colon and a value"),
          _u => Http.fault.or(Http.host.fault(version,
            Http.head.values(t, "host")),
            _v => Http.head.fault.more(words, version, t)))
          == Http.head.fault.lines(start <> t) : Maybe<&2, String>}
      {==}

def Laws.fault(before, ls):
  %Equal.sym(Bool, Http.head.stray.quick(before, False{}),
    Http.head.stray(before, False{}), Laws.stray(before, False{})) :
    {Http.fault.or(Http.fault.when(_,
      "the request head has a CR without an LF, or a NUL"),
      _u => Http.fault.or(Http.fault.when(
        Http.head.folded.quick(before, False{}),
        "a header line starts with whitespace"),
        _v => Http.head.fault.lines.quick(ls)))
      == Http.head.fault.of(before, ls) : Maybe<&2, String>}
  %Equal.sym(Bool, Http.head.folded.quick(before, False{}),
    Http.head.folded(before, False{}), Laws.folded(before, False{})) :
    {Http.fault.or(Http.fault.when(Http.head.stray(before, False{}),
      "the request head has a CR without an LF, or a NUL"),
      _u => Http.fault.or(Http.fault.when(_,
        "a header line starts with whitespace"),
        _v => Http.head.fault.lines.quick(ls)))
      == Http.head.fault.of(before, ls) : Maybe<&2, String>}
  %Equal.sym(Maybe<&2, String>, Http.head.fault.lines.quick(ls),
    Http.head.fault.lines(ls), lines_fault(ls)) :
    {Http.fault.or(Http.fault.when(Http.head.stray(before, False{}),
      "the request head has a CR without an LF, or a NUL"),
      _u => Http.fault.or(Http.fault.when(Http.head.folded(before, False{}),
        "a header line starts with whitespace"),
        _v => _))
      == Http.head.fault.of(before, ls) : Maybe<&2, String>}
  {==}

def Laws.clear(before):
  Walk.lines(before, False{})
