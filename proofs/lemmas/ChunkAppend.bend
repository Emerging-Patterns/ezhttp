# the machine over two texts in turn, and what it keeps of them
import Base
import ../../src/chunkline.bend as Line
import ./LoopsAreWalks.bend as L

# the state, the data, the count and the mark of a text split in two
law text:
  for x: String
  for +y: String
  for +s: Line.Scan
  {Line.scan.text(x ++ y, s) == Line.scan.text(y, Line.scan.text(x, s))
    : Line.Scan}

def text(x, y, s):
  match x:
    case SNil{}:
      {==}
    case SCon{+c, rest}:
      text(rest, y, Line.scan.octet(s, c))

law keeps:
  for s: Line.Scan
  for +c: Char
  for +a: String
  for +b: String
  {Line.scan.keeps(s, c, a ++ b) == Line.scan.keeps(s, c, a) ++ b : String}

def keeps(s, c, a, b):
  match s:
    case Line.Octets{left}:
      match left:
        case 0n:
          {==}
        case 1n+_more:
          {==}
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      {==}
    case Line.Finished{_clean}:
      {==}
    case Line.BadSize{}:
      {==}
    case Line.Long{}:
      {==}
    case Line.Short{}:
      {==}

law data:
  for x: String
  for +y: String
  for +s: Line.Scan
  {Line.scan.data(x ++ y, s)
    == Line.scan.data(x, s) ++ Line.scan.data(y, Line.scan.text(x, s))
    : String}

def data(x, y, s):
  match x:
    case SNil{}:
      {==}
    case SCon{+c, +rest}:
      +next = Line.scan.octet(s, c)
      %Equal.sym(String, Line.scan.data(rest ++ y, next),
        Line.scan.data(rest, next)
          ++ Line.scan.data(y, Line.scan.text(rest, next)),
        data(rest, y, next))
        : {Line.scan.keeps(s, c, _)
          == Line.scan.keeps(s, c, Line.scan.data(rest, next))
            ++ Line.scan.data(y, Line.scan.text(rest, next)) : String}
      keeps(s, c, Line.scan.data(rest, next),
        Line.scan.data(y, Line.scan.text(rest, next)))

law and_assoc:
  for a: Bool
  for b: Bool
  for c: Bool
  {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}

def and_assoc(a, b, c):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

law unmarked:
  for x: String
  for +y: String
  for +s: Line.Scan
  {Line.scan.unmarked(x ++ y, s) == Bool.and(Line.scan.unmarked(x, s),
    Line.scan.unmarked(y, Line.scan.text(x, s))) : Bool}

def unmarked(x, y, s):
  match x:
    case SNil{}:
      {==}
    case SCon{+c, +rest}:
      +next = Line.scan.octet(s, c)
      +m = Bool.not(Line.scan.marked(next))
      %Equal.sym(Bool, Line.scan.unmarked(rest ++ y, next),
        Bool.and(Line.scan.unmarked(rest, next),
          Line.scan.unmarked(y, Line.scan.text(rest, next))),
        unmarked(rest, y, next))
        : {Bool.and(m, _) == Bool.and(Bool.and(m,
          Line.scan.unmarked(rest, next)),
          Line.scan.unmarked(y, Line.scan.text(rest, next))) : Bool}
      and_assoc(m, Line.scan.unmarked(rest, next),
        Line.scan.unmarked(y, Line.scan.text(rest, next)))
