# what a Transfer-Encoding list is made of, and what its last item means
import Base
import ../../src/http.bend as Http

# whether a character is a space or a tab
def blank(+c: Char) -> Bool:
  Bool.or(Char.is_eq(c, ' '), Char.is_eq(c, '\t'))

# whether a string is spaces and tabs only
def blanks(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{+c, t}:
      Bool.and(blank(c), blanks(t))

# whether a string holds no space, tab, comma or CR
def item(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{+c, t}:
      Bool.and(Bool.not(Bool.or(blank(c), Bool.or(Char.is_eq(c, ','),
        Char.is_eq(c, '\r')))), item(t))

# the coding a message is framed by, by whether its last item is chunked
def named(chunked: Bool) -> Http.Coding:
  match chunked:
    case True{}:
      Http.ByChunks{}
    case False{}:
      Http.OtherCoding{}

# whether a message has a Transfer-Encoding at all
def present(te: Http.Coding) -> Bool:
  match te:
    case Http.NoCoding{}:
      False{}
    case Http.ByChunks{}:
      True{}
    case Http.OtherCoding{}:
      True{}

# whether a message is framed by its chunks
def by_chunks(te: Http.Coding) -> Bool:
  match te:
    case Http.NoCoding{}:
      False{}
    case Http.ByChunks{}:
      True{}
    case Http.OtherCoding{}:
      False{}
