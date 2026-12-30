# ezhttp/src/safe: what may stand on the lines of a message head, so that
# text a caller passes on (a header value, a URL) cannot add a line, a field
# or a word to it. A message head is read line by line (RFC 9112 §2.2), so a
# CR or LF inside a field value starts a field its writer never asked for.
#
# The client does not send a request that holds such text
# (src/wirespec.bend's wire.plan, laws/UnsafeRequestNotSent.bend); a reply is
# written with a space in place of each such character (src/http.bend's
# headers.flat, laws/ReplyFieldsKeepTheirLine.bend).
import Base

# the rest of a check once this character is known to pass or not
def all.step(ok: Bool, rest: Unit -> Bool) -> Bool:
  match ok:
    case True{}:
      rest(Unit{})
    case False{}:
      False{}

# --- a field value (RFC 9110 §5.5) ---

# CR, LF or NUL: the characters a field value must not hold
def breaks(+cp: U32) -> Bool:
  Bool.or(U32.is_eq(cp, 13), Bool.or(U32.is_eq(cp, 10), U32.is_eq(cp, 0)))

# whether a string holds no CR, LF or NUL
def value(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+cp}, t}:
      all.step(Bool.not(breaks(cp)), _u => value(t))

# a string with each CR, LF and NUL as a space, as RFC 9110 §5.5 replaces them
def flat(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{Chr{+cp}, t}:
      SCon{Chr{Bool.pick(U32, breaks(cp), 32, cp)}, flat(t)}

# --- a word of the request line (RFC 9112 §3) ---

# a space or a control character: what ends a word, or a line, for a reader
def gap(+cp: U32) -> Bool:
  Bool.or(U32.is_le(cp, 32), U32.is_eq(cp, 127))

# whether a string holds no space or control character
def solid(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+cp}, t}:
      all.step(Bool.not(gap(cp)), _u => solid(t))

# whether a string is one word: not empty, no space or control character
def word(+s: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(s)), solid(s))

# --- a token: a method or a field name (RFC 9110 §5.6.2) ---

# a digit or a letter
def alnum(+cp: U32) -> Bool:
  Bool.or(Bool.and(U32.is_le(48, cp), U32.is_le(cp, 57)),
    Bool.or(Bool.and(U32.is_le(65, cp), U32.is_le(cp, 90)),
      Bool.and(U32.is_le(97, cp), U32.is_le(cp, 122))))

# a mark a token may hold: ! # $ % & ' * + - . ^ _ ` | ~
def mark(+cp: U32) -> Bool:
  Bool.or(U32.is_eq(cp, 33),
    Bool.or(Bool.and(U32.is_le(35, cp), U32.is_le(cp, 39)),
      Bool.or(U32.is_eq(cp, 42),
        Bool.or(U32.is_eq(cp, 43),
          Bool.or(U32.is_eq(cp, 45),
            Bool.or(U32.is_eq(cp, 46),
              Bool.or(Bool.and(U32.is_le(94, cp), U32.is_le(cp, 96)),
                Bool.or(U32.is_eq(cp, 124), U32.is_eq(cp, 126)))))))))

# a character a token may hold
def tchar(+cp: U32) -> Bool:
  Bool.or(alnum(cp), mark(cp))

# the rest of a check unless this character has passed
def any.step(ok: Bool, rest: Unit -> Bool) -> Bool:
  match ok:
    case True{}:
      True{}
    case False{}:
      rest(Unit{})

# a small letter
def small(+cp: U32) -> Bool:
  Bool.and(U32.is_le(97, cp), U32.is_le(cp, 122))

# the same as tchar, sooner for the letters that names are mostly made of
def tchar.quick(+cp: U32) -> Bool:
  any.step(small(cp), _u => any.step(alnum(cp), _v => mark(cp)))

# whether every character of a string is one a token may hold
def tchars(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+cp}, t}:
      all.step(tchar(cp), _u => tchars(t))

# whether a string is a token: one word, every character a token's
def token(+s: String) -> Bool:
  Bool.and(word(s), tchars(s))
