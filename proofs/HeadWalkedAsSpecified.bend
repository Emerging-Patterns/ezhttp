# proofs of laws/HeadWalkedAsSpecified.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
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

def Laws.fault(before, ls):
  %Equal.sym(Bool, Http.head.stray.quick(before, False{}),
    Http.head.stray(before, False{}), Laws.stray(before, False{})) :
    {Http.fault.or(Http.fault.when(_,
      "the request head has a CR without an LF, or a NUL"),
      _u => Http.fault.or(Http.fault.when(
        Http.head.folded.quick(before, False{}),
        "a header line starts with whitespace"),
        _v => Http.head.fault.lines(ls)))
      == Http.head.fault.of(before, ls) : Maybe<&2, String>}
  %Equal.sym(Bool, Http.head.folded.quick(before, False{}),
    Http.head.folded(before, False{}), Laws.folded(before, False{})) :
    {Http.fault.or(Http.fault.when(Http.head.stray(before, False{}),
      "the request head has a CR without an LF, or a NUL"),
      _u => Http.fault.or(Http.fault.when(_,
        "a header line starts with whitespace"),
        _v => Http.head.fault.lines(ls)))
      == Http.head.fault.of(before, ls) : Maybe<&2, String>}
  {==}

def Laws.clear(before):
  Walk.lines(before, False{})
