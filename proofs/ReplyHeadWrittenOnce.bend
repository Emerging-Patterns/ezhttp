# proofs of laws/ReplyHeadWrittenOnce.bend
import Base
import ../src/http.bend as Http
import ../src/safe.bend as Safe
import ../laws/ReplyHeadWrittenOnce.bend as Laws
import ./lemmas/BaseEqualities.bend as M1

# a text with no CR, LF or NUL is itself once flattened; `bad` says whether
# its first character is one
law clean_on:
  for +cp: U32
  for +t: String
  for bad: Bool
  for +e: {Safe.all.step(Bool.not(bad), _u => Safe.value(t)) == True{} : Bool}
  for ih: @h: {Safe.value(t) == True{} : Bool} -> {Safe.flat(t) == t : String}
  {SCon{Chr{Bool.pick(U32, bad, 32, cp)}, Safe.flat(t)} == SCon{Chr{cp}, t}
    : String}

def clean_on(cp, t, bad, e, ih):
  match bad:
    case True{}:
      M1.eq.bit.absurd(&2, {SCon{Chr{32}, Safe.flat(t)} == SCon{Chr{cp}, t}
        : String}, e)
    case False{}:
      Equal.cong(String, String, r => SCon{Chr{cp}, r}, Safe.flat(t), t, ih(e))

law clean:
  for s: String
  for e: {Safe.value(s) == True{} : Bool}
  {Safe.flat(s) == s : String}

def clean(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+cp}, +t}:
      clean_on(cp, t, Safe.breaks(cp), e, h => clean(t, h))

law flat_or:
  for +s: String
  for ok: Bool
  for h: {Safe.value(s) == ok : Bool}
  {Http.reply.flat.or(s, ok) == Safe.flat(s) : String}

def flat_or(s, ok, h):
  match ok:
    case False{}:
      {==}
    case True{}:
      Equal.sym(String, Safe.flat(s), s, clean(s, h))

law flat:
  for +s: String
  {Http.reply.flat(s) == Safe.flat(s) : String}

def flat(s):
  flat_or(s, Safe.value(s), {==})

# a header line and what follows it, appended either way
law line_tail:
  for b: String
  for l: String
  for r: String
  {b ++ "\r\n" ++ l ++ r == ((b ++ "\r\n") ++ l) ++ r : String}

def line_tail(b, l, r):
  match b:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Equal.cong(String, String, x => SCon{h, x}, t ++ "\r\n" ++ l ++ r,
        ((t ++ "\r\n") ++ l) ++ r, line_tail(t, l, r))

law line:
  for a: String
  for +b: String
  for +l: String
  for +r: String
  {a ++ ": " ++ b ++ "\r\n" ++ l ++ r == ((a ++ ": " ++ b ++ "\r\n") ++ l) ++ r
    : String}

def line(a, b, l, r):
  match a:
    case SNil{}:
      Equal.cong(String, String, x => ": " ++ x, b ++ "\r\n" ++ l ++ r,
        ((b ++ "\r\n") ++ l) ++ r, line_tail(b, l, r))
    case SCon{h, t}:
      Equal.cong(String, String, x => SCon{h, x},
        t ++ ": " ++ b ++ "\r\n" ++ l ++ r,
        ((t ++ ": " ++ b ++ "\r\n") ++ l) ++ r, line(t, b, l, r))

# the fields written, onto what follows them
law onto:
  for hs: List<&2, Http.Header>
  for +r: String
  {Http.reply.lines.onto(hs, r)
    == Http.headers.lines(Http.headers.flat(hs)) ++ r : String}

def onto(hs, r):
  match hs:
    case []:
      {==}
    case Http.H{+name, +value} <> +t:
      +more = {Http.headers.lines(Http.headers.flat(t)) : String}
      %Equal.sym(String, Http.reply.flat(name), Safe.flat(name), flat(name)) :
        {_ ++ ": " ++ Http.reply.flat(value) ++ "\r\n"
          ++ Http.reply.lines.onto(t, r)
          == Http.headers.lines(Http.headers.flat(Http.H{name, value} <> t))
            ++ r : String}
      %Equal.sym(String, Http.reply.flat(value), Safe.flat(value),
        flat(value)) :
        {Safe.flat(name) ++ ": " ++ _ ++ "\r\n" ++ Http.reply.lines.onto(t, r)
          == Http.headers.lines(Http.headers.flat(Http.H{name, value} <> t))
            ++ r : String}
      %Equal.sym(String, Http.reply.lines.onto(t, r), more ++ r, onto(t, r)) :
        {Safe.flat(name) ++ ": " ++ Safe.flat(value) ++ "\r\n" ++ _
          == Http.headers.lines(Http.headers.flat(Http.H{name, value} <> t))
            ++ r : String}
      line(Safe.flat(name), Safe.flat(value), more, r)

law length_tail:
  for d: String
  for +r: String
  {d ++ "\r\n" ++ r == ((d ++ "\r\n") ++ "") ++ r : String}

def length_tail(d, r):
  match d:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Equal.cong(String, String, x => SCon{h, x}, t ++ "\r\n" ++ r,
        ((t ++ "\r\n") ++ "") ++ r, length_tail(t, r))

law length:
  for +n: Nat
  for none: Bool
  for +r: String
  {Http.reply.clen.onto(n, none, r) == Http.clen.line(n, none) ++ r : String}

def length(n, none, r):
  match none:
    case True{}:
      {==}
    case False{}:
      +d = Nat.show(n)
      %Equal.sym(String, d ++ "\r\n" ++ r, ((d ++ "\r\n") ++ "") ++ r,
        length_tail(d, r)) :
        {"Content-Length: " ++ _ == Http.clen.line(n, False{}) ++ r : String}
      {==}

law head:
  for on: Bool
  for +status: U32
  for +headers: List<&2, Http.Header>
  for +n: Nat
  for +none: Bool
  for +rest: String
  {Http.respond.head.with.quick(on, status, headers, n, none, rest)
    == Http.respond.head.with(on, status, headers, n, none, rest) : String}

def head(on, status, headers, n, none, rest):
  +tail = {"\r\n" ++ rest : String}
  %Equal.sym(String,
    Http.reply.lines.onto(headers, Http.reply.clen.onto(n, none, tail)),
    Http.headers.lines(Http.headers.flat(headers))
      ++ Http.reply.clen.onto(n, none, tail),
    onto(headers, Http.reply.clen.onto(n, none, tail))) :
    {"HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ Http.conn.line(on) ++ _
      == Http.respond.head.with(on, status, headers, n, none, rest) : String}
  %Equal.sym(String, Http.reply.clen.onto(n, none, tail),
    Http.clen.line(n, none) ++ tail, length(n, none, tail)) :
    {"HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ Http.conn.line(on)
      ++ Http.headers.lines(Http.headers.flat(headers)) ++ _
      == Http.respond.head.with(on, status, headers, n, none, rest) : String}
  {==}

def Laws.reply(on, bare, status, headers, body):
  match bare:
    case True{}:
      head(on, status, headers, 0n, Http.respond.unsaid(on, True{}, 0n), "")
    case False{}:
      +n = Http.utf8.len(body)
      head(on, status, headers, n, Http.respond.unsaid(on, False{}, n), body)
