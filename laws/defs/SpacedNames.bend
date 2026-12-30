# whether a header line has a blank before its first colon
import Base
import ../../src/http.bend as Http

# one character of a header line: its first colon ends the name
def name.spaced.step(colon: Bool, sp: Bool, rest: Unit -> Bool) -> Bool:
  match colon:
    case True{}:
      sp
    case False{}:
      rest(Unit{})

# whether a header line has a space or tab before its first colon; `sp` says
# whether the character before this text is one
def name.spaced(line: String, sp: Bool) -> Bool:
  match line:
    case SNil{}:
      False{}
    case SCon{+h, t}:
      name.spaced.step(Char.is_eq(h, ':'), sp, _u => name.spaced(t, Http.blank(h)))
