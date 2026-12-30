# ezhttp/src/next: whether the server's connection goes on after a request
# (RFC 9112 §9.3), and which octets the next request starts with. server.bend
# acts on these answers; src/keep.bend holds the client's.
#
# A connection goes on only when both ends are sure where the request ended
# and where its reply does. Anything else ends it, which is always allowed
# (RFC 9112 §9.6).
import Base
import ./safe.bend as Safe
import ./http.bend as Http

# what comes after a request on its connection: nothing, as the connection
# ends with the reply; or the next request, with what has arrived of it
# already, and whether the one before it was HTTP/1.0
type Next is Data:
  Ends{}
  Goes{old: Bool, left: String}

# --- what the client asks for (laws/ConnectionGoesOnWhenAsked.bend) ---

# whether a comma list has this item, in any case, the blanks around it left
# out (RFC 9110 §5.6.1)
def next.item(items: List<&2, String>, +name: String) -> Bool:
  match items:
    case []:
      False{}
    case h <> t:
      Bool.or(String.eq(String.to_lower(Http.blanks.trim(h)), name),
        next.item(t, name))

# whether the values of the Connection fields, which are one list (RFC 9110
# §5.3), have this option
def next.option(vs: List<&2, String>, +name: String) -> Bool:
  match vs:
    case []:
      False{}
    case v <> t:
      Bool.or(next.item(String.split(v, ','), name), next.option(t, name))

# whether a client that speaks this version and sent these Connection values
# has its connection go on
def next.asked(+version: String, +options: List<&2, String>) -> Bool:
  Bool.and(Bool.not(next.option(options, "close")),
    Bool.or(String.eq(version, "HTTP/1.1"),
      Bool.and(String.eq(version, "HTTP/1.0"),
        next.option(options, "keep-alive"))))

# --- a head that reads one way only (laws/UnclearRequestEndsConnection.bend) ---

# whether each LF of a head comes after a CR; `cr` says whether the character
# before this text is one
def next.lines(s: String, cr: Bool) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{+h, t}:
      Safe.all.step(Bool.or(cr, Bool.not(Char.is_eq(h, '\n'))),
        _u => next.lines(t, Char.is_eq(h, '\r')))

# whether a field name may hold this character (RFC 9110 §5.6.2)
def next.tchar(+c: Char) -> Bool:
  Http.search.step(Char.is_alpha(c), _u =>
    Http.search.step(Char.is_digit(c), _v =>
      String.contains("-_!#$%&'*+.^`|~", SCon{c, ""})))

# one character of a field line: its first colon ends the name, which is to
# have a character at least
def next.field.step(
  colon: Bool,
  +h: Char,
  named: Bool,
  rest: Unit -> Bool
) -> Bool:
  match colon:
    case True{}:
      named
    case False{}:
      Safe.all.step(next.tchar(h), rest)

# whether a line is a field: a name, all of it characters a name may hold,
# then a colon; `named` says whether a character of the name came before
def next.field(line: String, named: Bool) -> Bool:
  match line:
    case SNil{}:
      False{}
    case SCon{+h, t}:
      next.field.step(Char.is_eq(h, ':'), h, named, _u => next.field(t, True{}))

# whether every line is one
def next.fields(ls: List<&2, String>) -> Bool:
  match ls:
    case []:
      True{}
    case h <> t:
      Safe.all.step(next.field(h, False{}), _u => next.fields(t))

# --- what is left after a request's body (laws/RequestsTakenInTurn.bend) ---

# a text without its first n octets, or none when it has fewer
def next.skip(n: Nat, s: String) -> Maybe<&2, String>:
  match n s:
    case 0n rest:
      Some{rest}
    case 1n+_m SNil{}:
      None{}
    case 1n+m SCon{_h, t}:
      next.skip(m, t)

# a text without its first two characters, when they are a CRLF
def next.crlf(+s: String, there: Bool) -> Maybe<&2, String>:
  match there:
    case False{}:
      None{}
    case True{}:
      Some{String.drop(s, 2n)}

# a text without the CRLF it starts with, or none when it starts with
# something else
def next.line(+s: String) -> Maybe<&2, String>:
  next.crlf(s, String.starts_with(s, "\r\n"))

# what `rest` makes of a text, when there is one
def next.then(
  m: Maybe<&2, String>,
  rest: String -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{s}:
      rest(s)

# a chunk of n octets: the last one, after which a blank line ends the body,
# or its octets and their CRLF, and on to the next. After trailer fields
# nothing is left, as far as this says.
def next.chunk(
  n: Nat,
  after: String,
  rest: String -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match n:
    case 0n:
      next.line(after)
    case 1n+m:
      next.then(next.then(next.skip(1n+m, after), s => next.line(s)),
        t => rest(t))

# a chunk-size line once it is known whether it is a size and nothing else
def next.size(
  ok: Bool,
  before: String,
  after: String,
  rest: String -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match ok:
    case False{}:
      None{}
    case True{}:
      next.chunk(Http.hexlen(before), after, rest)

# whether a chunk-size line is a size and nothing else: hex digits, with no
# extension and no blanks
def next.plain(+before: String) -> Bool:
  Bool.and(Http.hex.digits(before), Http.hex.well(Http.chunks.token(before)))

# a chunk-size line that has arrived, or none
def next.sized(
  c: Http.Cut,
  rest: String -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match c:
    case Http.NoCut{}:
      None{}
    case Http.Cut{+before, after}:
      next.size(next.plain(before), before, after, rest)

# what is left after a chunked body
def next.chunks(fuel: Nat, s: String) -> Maybe<&2, String>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      next.sized(Http.divide(s, "\r\n"), t => next.chunks(f, t))

# what is left after a body of a length that reads
def next.length(l: Http.Length, after: String) -> Maybe<&2, String>:
  match l:
    case Http.NoLength{}:
      None{}
    case Http.Length{n}:
      next.skip(n, after)
    case Http.BadLength{}:
      None{}

# what is left after a body with this coding, once it is known whether that is
# the one word of its one Transfer-Encoding field; `most` as next.chunks has
# its fuel
def next.coded(
  te: Http.Coding,
  one: Bool,
  most: Nat,
  after: String
) -> Maybe<&2, String>:
  match te one:
    case Http.ByChunks{} True{}:
      next.chunks(most, after)
    case Http.ByChunks{} False{}:
      None{}
    case Http.NoCoding{} _:
      None{}
    case Http.OtherCoding{} _:
      None{}

# what is left after a body that says nothing of its coding, given the values
# of its Content-Length fields: all of it when there are none, as there is no
# body then (RFC 9112 §6.3 item 7)
def next.uncoded(lens: List<&2, String>, after: String) -> Maybe<&2, String>:
  match lens:
    case []:
      Some{after}
    case n <> ns:
      match ns:
        case []:
          next.length(Http.clen.read([n]), after)
        case _m <> _ms:
          None{}

# what is left after a request's body, given the values of its
# Transfer-Encoding and its Content-Length fields: none when they do not say
# once, and plainly, where the body ends, it has not all arrived, or it has
# more than `most` chunks
def next.left(
  codings: List<&2, String>,
  lens: List<&2, String>,
  most: Nat,
  after: String
) -> Maybe<&2, String>:
  match codings:
    case []:
      next.uncoded(lens, after)
    case +c <> cs:
      match cs lens:
        case Nil{} Nil{}:
          next.coded(Http.coding.read([c]),
            String.eq(String.to_lower(c), "chunked"), most, after)
        case Nil{} _n <> _ns:
          None{}
        case _d <> _ds _:
          None{}

# --- the two together ---

# the most chunks a body is followed through
def next.most() -> Nat:
  4294967295n

# what comes next, once it is known what is left
def next.goes(old: Bool, m: Maybe<&2, String>) -> Next:
  match m:
    case None{}:
      Ends{}
    case Some{left}:
      Goes{old, left}

# what comes next, once it is known whether the connection may go on
def next.when(ok: Bool, old: Bool, m: Unit -> Maybe<&2, String>) -> Next:
  match ok:
    case False{}:
      Ends{}
    case True{}:
      next.goes(old, m(Unit{}))

# whether a head reads one way only, given its lines
def next.clear(before: String, +ls: List<&2, String>) -> Bool:
  match ls:
    case []:
      False{}
    case _start <> t:
      Safe.all.step(next.lines(before, False{}), _u => next.fields(t))

# what comes after a request, given its head, the head's lines and what is
# left after its body
def next.lined.by(
  before: String,
  +ls: List<&2, String>,
  left: Unit -> Maybe<&2, String>
) -> Next:
  +version = Http.version.of(Http.first(ls))
  next.when(Bool.and(next.asked(version, Http.head.values(ls, "connection")),
    next.clear(before, ls)), String.eq(version, "HTTP/1.0"), left)

# the same, given what arrived after the head
def next.lined(before: String, +ls: List<&2, String>, after: String) -> Next:
  next.lined.by(before, ls,
    _u => next.left(Http.head.values(ls, "transfer-encoding"),
      Http.head.values(ls, "content-length"), next.most(), after))

# what comes after a request that was parsed: nothing after a bad one
def next.of(
  bad: Bool,
  before: String,
  +ls: List<&2, String>,
  after: String
) -> Next:
  match bad:
    case True{}:
      Ends{}
    case False{}:
      next.lined(before, ls, after)

# --- the reply (laws/ReplyEndsWhereItSays.bend) ---

# a field's value in front of the rest, when it has the name asked for
def next.value(
  hit: Bool,
  value: String,
  rest: List<&2, String>
) -> List<&2, String>:
  match hit:
    case False{}:
      rest
    case True{}:
      value <> rest

# the values a reply's fields give this name
def next.values(hs: List<&2, Http.Header>, +name: String) -> List<&2, String>:
  match hs:
    case []:
      []
    case Http.H{n, v} <> t:
      next.value(String.eq(String.to_lower(Http.blanks.trim(n)), name), v,
        next.values(t, name))

# whether a reply's own fields say something of its length, beside what the
# server writes of it
def next.says(hs: List<&2, Http.Header>) -> Bool:
  match hs:
    case []:
      False{}
    case Http.H{n, v} <> t:
      +name = String.to_lower(Http.blanks.trim(n))
      Bool.or(Bool.or(String.eq(name, "content-length"),
        String.eq(name, "transfer-encoding")), next.says(t))

# whether a client can tell where a reply ends: a bare one (step.bare) ends
# with its head; another by what the server writes of its length, unless the
# reply's own fields say something of it too, or it is chunked and the client
# is one that does not know chunks (HTTP/1.0, RFC 9112 §6.1)
def next.ended(bare: Bool, unknown: Bool, hs: List<&2, Http.Header>) -> Bool:
  match bare:
    case True{}:
      True{}
    case False{}:
      Bool.and(Bool.not(unknown), Bool.not(next.says(hs)))

# whether a status is one a reply ends with: 1xx has another reply to come
# (RFC 9110 §15.2)
def next.final(+status: U32) -> Bool:
  Bool.and(U32.is_ge(status, 200), U32.is_lt(status, 1000))

# what comes next, unless the connection is to end
def next.unless(ends: Bool, n: Next) -> Next:
  match ends:
    case True{}:
      Ends{}
    case False{}:
      n

# what comes after a reply with this status and these fields: whether it is
# `bare`, and whether it is a `stream` of chunks
def next.reply(
  n: Next,
  bare: Bool,
  stream: Bool,
  +status: U32,
  +hs: List<&2, Http.Header>
) -> Next:
  match n:
    case Ends{}:
      Ends{}
    case Goes{+old, left}:
      next.unless(Bool.or(Bool.not(next.final(status)),
        Bool.or(next.option(next.values(hs, "connection"), "close"),
          Bool.not(next.ended(bare, Bool.and(stream, old), hs)))),
        Goes{old, left})

# whether the connection goes on
def next.on(n: Next) -> Bool:
  match n:
    case Ends{}:
      False{}
    case Goes{_old, _left}:
      True{}
