# next.lines.go finds what next.lines does (src/next.bend)
import Base
import ../../src/next.bend as Next
import ../../src/safe.bend as Safe

# whether one LF has no CR, the walk agreeing on the rest
law lines_on:
  for t: String
  for +cr: Bool
  for ok: Bool
  for +e: {Next.next.lines.go(t, cr, True{}) == Next.next.lines(t, cr) : Bool}
  {Next.next.lines.go(t, cr, ok)
    == Safe.all.step(ok, _u => Next.next.lines(t, cr)) : Bool}

def lines_on(t, cr, ok, e):
  match t ok:
    case _ True{}:
      e
    case SNil{} False{}:
      {==}
    case SCon{Chr{_}, _} False{}:
      {==}

# from the start of a text
law lines:
  for s: String
  for +cr: Bool
  {Next.next.lines.go(s, cr, True{}) == Next.next.lines(s, cr) : Bool}

def lines(s, cr):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      lines_on(t, U32.is_eq(c, 13), Bool.or(cr, U32.is_ne(c, 10)),
        lines(t, U32.is_eq(c, 13)))
