# A request's head is walked by the codes of its characters, and what that
# finds is what the definitions that say what each check means find
# (head.stray, head.folded, next.lines): a CR without an LF or a NUL, a line
# that starts with a space or a tab, an LF without a CR. So the reasons a
# head is refused for, and whether its connection is kept, are those of the
# definitions. A server finds a line that names no field with a walk too, and
# it is head.unnamed's finding. This holds for every text, whatever its characters are, octets
# that are no UTF-8 among them.
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next

# LAW: the walk for a CR without an LF, or a NUL
law stray:
  for s: String
  for cr: Bool
  {Http.head.stray.quick(s, cr) == Http.head.stray(s, cr) : Bool}

# LAW: the walk for a line that starts with whitespace
law folded:
  for s: String
  for first: Bool
  {Http.head.folded.quick(s, first) == Http.head.folded(s, first) : Bool}

# LAW: the walk for a header line's name and colon
law named:
  for line: String
  {Http.line.named.quick(line) == Http.line.named(line) : Bool}

# LAW: so whether some line names no field
law unnamed:
  for ls: List<&2, String>
  {Http.head.unnamed.quick(ls) == Http.head.unnamed(ls) : Bool}

# LAW: why a server refuses a head is why the head is refused
law fault:
  for +before: String
  for ls: List<&2, String>
  {Http.head.fault.quick(before, ls) == Http.head.fault.of(before, ls)
    : Maybe<&2, String>}

# LAW: a head is clear when each of its LFs comes after a CR
law clear:
  for before: String
  {Next.next.clear(before) == Next.next.lines(before, False{}) : Bool}
