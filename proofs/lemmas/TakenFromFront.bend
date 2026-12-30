# a reader that takes a front of a text and leaves the rest takes the same
# front whatever comes after it
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../JoinedPiecesAreText.bend as J
import ./BaseEqualities.bend as M1
import ./CutBackTogether.bend as Cut
import ./DropNothing.bend as Drop
import ./WalksOverAppendedText.bend as W

# `s` is some front and then `left`, and `read` leaves whatever is put after
# that front
def Taken(
  -read: String -> Maybe<&2, String>,
  +s: String,
  +left: String
) -> Type:
  (&t: String -> ({t ++ left == s : String} & (@z: String ->
    {read(t ++ z) == Some{z} : Maybe<&2, String>})))

# nothing is no text
law none_some:
  for -P: Type
  for x: String
  for e: {Some{x} == None{} : Maybe<&2, String>}
  P

def none_some(P, x, e):
  M1.eq.bit.absurd(&1, P, Equal.sym(Bool, True{}, False{},
    Equal.cong(Maybe<&2, String>, Bool, m => Maybe.is_some(&2, String, m),
      Some{x}, None{}, e)))

# --- one reader after another ---

law taken_then:
  for -f: String -> Maybe<&2, String>
  for -g: String -> Maybe<&2, String>
  for +s: String
  for +u: String
  for +left: String
  for tf: Taken(f, s, u)
  for tg: Taken(g, u, left)
  Taken(x => Next.next.then(f(x), y => g(y)), s, left)

def taken_then(f, g, s, u, left, tf, tg):
  (+a, (wa, ka)) = tf
  (+b, (wb, kb)) = tg
  (a ++ b, (Equal.trans(String, (a ++ b) ++ left, a ++ (b ++ left), s,
    J.app_assoc(a, b, left),
    Equal.trans(String, a ++ (b ++ left), a ++ u, s,
      Equal.cong(String, String, x => a ++ x, b ++ left, u, wb), wa)),
    +z =>
      %Equal.sym(String, (a ++ b) ++ z, a ++ (b ++ z), J.app_assoc(a, b, z))
        : {Next.next.then(f(_), y => g(y)) == Some{z} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, f(a ++ (b ++ z)), Some{b ++ z},
        ka(b ++ z))
        : {Next.next.then(_, y => g(y)) == Some{z} : Maybe<&2, String>}
      kb(z)))

# when the second reader left something, so did the first
law taken_both.arm:
  for -f: String -> Maybe<&2, String>
  for -g: String -> Maybe<&2, String>
  for +s: String
  for +left: String
  for m: Maybe<&2, String>
  for +em: {m == f(s) : Maybe<&2, String>}
  for e: {Some{left} == Next.next.then(m, y => g(y)) : Maybe<&2, String>}
  for tf: @+u: String -> @e: {Some{u} == f(s) : Maybe<&2, String>} ->
    Taken(f, s, u)
  for tg: @+u: String -> @e: {Some{left} == g(u) : Maybe<&2, String>} ->
    Taken(g, u, left)
  Taken(x => Next.next.then(f(x), y => g(y)), s, left)

def taken_both.arm(f, g, s, left, m, em, e, tf, tg):
  match m:
    case None{}:
      none_some(Taken(x => Next.next.then(f(x), y => g(y)), s, left), left, e)
    case Some{+u}:
      taken_then(f, g, s, u, left, tf(u, em), tg(u, e))

law taken_both:
  for -f: String -> Maybe<&2, String>
  for -g: String -> Maybe<&2, String>
  for +s: String
  for +left: String
  for +m: Maybe<&2, String>
  for +em: {m == f(s) : Maybe<&2, String>}
  for +e: {Some{left} == Next.next.then(f(s), y => g(y)) : Maybe<&2, String>}
  for tf: @+u: String -> @e: {Some{u} == f(s) : Maybe<&2, String>} ->
    Taken(f, s, u)
  for tg: @+u: String -> @e: {Some{left} == g(u) : Maybe<&2, String>} ->
    Taken(g, u, left)
  Taken(x => Next.next.then(f(x), y => g(y)), s, left)

def taken_both(f, g, s, left, m, em, e, tf, tg):
  taken_both.arm(f, g, s, left, m, em,
    Equal.trans(Maybe<&2, String>, Some{left}, Next.next.then(f(s), y => g(y)),
      Next.next.then(m, y => g(y)), e,
      Equal.cong(Maybe<&2, String>, Maybe<&2, String>,
        x => Next.next.then(x, y => g(y)), f(s), m,
        Equal.sym(Maybe<&2, String>, m, f(s), em))), tf, tg)

# --- octets ---

law some_is:
  for +a: String
  for +b: String
  for e: {Some{a} == Some{b} : Maybe<&2, String>}
  {a == b : String}

def some_is(a, b, e):
  Equal.cong(Maybe<&2, String>, String,
    m => Maybe.default(&2, String, m, ""), Some{a}, Some{b}, e)

law skip_taken.more:
  for +m: Nat
  for +h: Char
  for +t: String
  for +left: String
  for ih: Taken(x => Next.next.skip(m, x), t, left)
  Taken(x => Next.next.skip(1n+m, x), SCon{h, t}, left)

def skip_taken.more(m, h, t, left, ih):
  (+a, (w, k)) = ih
  (SCon{h, a}, (Equal.cong(String, String, x => SCon{h, x}, a ++ left, t, w),
    z => k(z)))

law skip_taken:
  for +n: Nat
  for +s: String
  for +left: String
  for e: {Some{left} == Next.next.skip(n, s) : Maybe<&2, String>}
  Taken(x => Next.next.skip(n, x), s, left)

def skip_taken(n, s, left, e):
  match n s:
    case 0n s:
      ("", (some_is(left, s, e), _z => {==}))
    case 1n+m SNil{}:
      none_some(Taken(x => Next.next.skip(1n+m, x), "", left), left, e)
    case 1n+m SCon{h, +t}:
      skip_taken.more(m, h, t, left, skip_taken(m, t, left, e))

# --- the CRLF ---

law line_taken.arm:
  for +s: String
  for +left: String
  for there: Bool
  for +et: {there == String.starts_with(s, "\r\n") : Bool}
  for e: {Some{left} == Next.next.crlf(s, there) : Maybe<&2, String>}
  Taken(x => Next.next.line(x), s, left)

def line_taken.arm(s, left, there, et, e):
  match there:
    case False{}:
      none_some(Taken(x => Next.next.line(x), s, left), left, e)
    case True{}:
      ("\r\n", (Equal.trans(String, "\r\n" ++ left,
        "\r\n" ++ String.drop(s, 2n), s,
        Equal.cong(String, String, x => "\r\n" ++ x, left, String.drop(s, 2n),
          some_is(left, String.drop(s, 2n), e)),
        Cut.sw_back(s, "\r\n", et)),
        +z => Equal.cong(String, Maybe<&2, String>, x => Some{x},
          String.drop(z, 0n), z, Drop.eq.drop_zero(z))))

law line_taken:
  for +s: String
  for +left: String
  for e: {Some{left} == Next.next.line(s) : Maybe<&2, String>}
  Taken(x => Next.next.line(x), s, left)

def line_taken(s, left, e):
  line_taken.arm(s, left, String.starts_with(s, "\r\n"), {==}, e)

# --- a chunk ---

law chunk_taken:
  for n: Nat
  for -rest: String -> Maybe<&2, String>
  for +s: String
  for +left: String
  for +e: {Some{left} == Next.next.chunk(n, s, y => rest(y)) : Maybe<&2, String>}
  for ih: @+u: String -> @e: {Some{left} == rest(u) : Maybe<&2, String>} ->
    Taken(rest, u, left)
  Taken(x => Next.next.chunk(n, x, y => rest(y)), s, left)

def chunk_taken(n, rest, s, left, e, ih):
  match n:
    case 0n:
      line_taken(s, left, e)
    case 1n+m:
      +n = {1n+m : Nat}
      taken_both(
        x => Next.next.then(Next.next.skip(n, x), y => Next.next.line(y)), rest,
        s, left, Next.next.then(Next.next.skip(n, s), y => Next.next.line(y)),
        {==}, e,
        +u => +e2 => taken_both(x => Next.next.skip(n, x),
          y => Next.next.line(y), s, u, Next.next.skip(n, s), {==}, e2,
          +v => e3 => skip_taken(n, s, v, e3), +v => e3 => line_taken(v, u, e3)),
        ih)

law size_taken:
  for ok: Bool
  for +before: String
  for -rest: String -> Maybe<&2, String>
  for +s: String
  for +left: String
  for +e: {Some{left} == Next.next.size(ok, before, s, y => rest(y))
    : Maybe<&2, String>}
  for ih: @+u: String -> @e: {Some{left} == rest(u) : Maybe<&2, String>} ->
    Taken(rest, u, left)
  Taken(x => Next.next.size(ok, before, x, y => rest(y)), s, left)

def size_taken(ok, before, rest, s, left, e, ih):
  match ok:
    case False{}:
      none_some(Taken(x => Next.next.size(False{}, before, x, y => rest(y)), s,
        left), left, e)
    case True{}:
      chunk_taken(Http.hexlen(before), rest, s, left, e, ih)

# --- a chunk and its size line ---

law sized_taken.cut:
  for +s: String
  for +left: String
  for +before: String
  for +after: String
  for -rest: String -> Maybe<&2, String>
  for +ec: {Http.Cut{before, after} == Http.divide(s, "\r\n") : Http.Cut}
  for t: Taken(x => Next.next.size(Next.next.plain(before), before, x,
    y => rest(y)), after, left)
  Taken(x => Next.next.sized(Http.divide(x, "\r\n"), y => rest(y)), s, left)

def sized_taken.cut(s, left, before, after, rest, ec, t):
  (+a, (w, k)) = t
  (before ++ ("\r\n" ++ a), (Equal.trans(String,
    (before ++ ("\r\n" ++ a)) ++ left, before ++ ("\r\n" ++ (a ++ left)), s,
    J.app_assoc(before, "\r\n" ++ a, left),
    Equal.trans(String, before ++ ("\r\n" ++ (a ++ left)),
      before ++ ("\r\n" ++ after), s,
      Equal.cong(String, String, x => before ++ ("\r\n" ++ x), a ++ left, after,
        w), Cut.whole(s, "\r\n", before, after, ec))),
    +z =>
      %Equal.sym(String, (before ++ ("\r\n" ++ a)) ++ z,
        before ++ ("\r\n" ++ (a ++ z)), J.app_assoc(before, "\r\n" ++ a, z))
        : {Next.next.sized(Http.divide(_, "\r\n"), y => rest(y)) == Some{z}
          : Maybe<&2, String>}
      %Equal.sym(Http.Cut, Http.divide(before ++ ("\r\n" ++ (a ++ z)), "\r\n"),
        Http.Cut{before, a ++ z},
        Cut.again(s, '\r', "\n", before, after, a ++ z, ec))
        : {Next.next.sized(_, y => rest(y)) == Some{z} : Maybe<&2, String>}
      k(z)))

law sized_taken.arm:
  for +s: String
  for +left: String
  for c: Http.Cut
  for -rest: String -> Maybe<&2, String>
  for +ec: {c == Http.divide(s, "\r\n") : Http.Cut}
  for +e: {Some{left} == Next.next.sized(c, y => rest(y)) : Maybe<&2, String>}
  for ih: @+u: String -> @e: {Some{left} == rest(u) : Maybe<&2, String>} ->
    Taken(rest, u, left)
  Taken(x => Next.next.sized(Http.divide(x, "\r\n"), y => rest(y)), s, left)

def sized_taken.arm(s, left, c, rest, ec, e, ih):
  match c:
    case Http.NoCut{}:
      none_some(Taken(x => Next.next.sized(Http.divide(x, "\r\n"),
        y => rest(y)), s, left), left, e)
    case Http.Cut{+before, +after}:
      sized_taken.cut(s, left, before, after, rest, ec,
        size_taken(Next.next.plain(before), before, rest, after, left, e, ih))

law chunks_taken:
  for fuel: Nat
  for +s: String
  for +left: String
  for +e: {Some{left} == Next.next.chunks(fuel, s) : Maybe<&2, String>}
  Taken(x => Next.next.chunks(fuel, x), s, left)

def chunks_taken(fuel, s, left, e):
  match fuel:
    case 0n:
      none_some(Taken(_x => None{}, s, left), left, e)
    case 1n+f:
      sized_taken.arm(s, left, Http.divide(s, "\r\n"),
        x => Next.next.chunks(f, x), {==}, e,
        +u => +e2 => chunks_taken(f, u, left, e2))

# --- a body ---

law length_taken:
  for l: Http.Length
  for +s: String
  for +left: String
  for e: {Some{left} == Next.next.length(l, s) : Maybe<&2, String>}
  Taken(x => Next.next.length(l, x), s, left)

def length_taken(l, s, left, e):
  match l:
    case Http.NoLength{}:
      none_some(Taken(_x => None{}, s, left), left, e)
    case Http.Length{n}:
      skip_taken(n, s, left, e)
    case Http.BadLength{}:
      none_some(Taken(_x => None{}, s, left), left, e)

law uncoded_taken:
  for lens: List<&2, String>
  for +s: String
  for +left: String
  for e: {Some{left} == Next.next.uncoded(lens, s) : Maybe<&2, String>}
  Taken(x => Next.next.uncoded(lens, x), s, left)

def uncoded_taken(lens, s, left, e):
  match lens:
    case []:
      ("", (some_is(left, s, e), _z => {==}))
    case +n <> ns:
      match ns:
        case []:
          length_taken(Http.clen.read([n]), s, left, e)
        case _m <> _ms:
          none_some(Taken(_x => None{}, s, left), left, e)

law coded_taken:
  for te: Http.Coding
  for one: Bool
  for +most: Nat
  for +s: String
  for +left: String
  for +e: {Some{left} == Next.next.coded(te, one, most, s) : Maybe<&2, String>}
  Taken(x => Next.next.coded(te, one, most, x), s, left)

def coded_taken(te, one, most, s, left, e):
  match te one:
    case Http.ByChunks{} True{}:
      chunks_taken(most, s, left, e)
    case Http.ByChunks{} False{}:
      none_some(Taken(_x => None{}, s, left), left, e)
    case Http.NoCoding{} _:
      none_some(Taken(_x => None{}, s, left), left, e)
    case Http.OtherCoding{} _:
      none_some(Taken(_x => None{}, s, left), left, e)

law left_taken:
  for codings: List<&2, String>
  for lens: List<&2, String>
  for +most: Nat
  for +s: String
  for +left: String
  for +e: {Some{left} == Next.next.left(codings, lens, most, s) : Maybe<&2, String>}
  Taken(x => Next.next.left(codings, lens, most, x), s, left)

def left_taken(codings, lens, most, s, left, e):
  match codings:
    case []:
      uncoded_taken(lens, s, left, e)
    case +c <> cs:
      match cs lens:
        case Nil{} Nil{}:
          coded_taken(Http.coding.read([c]),
            String.eq(String.to_lower(c), "chunked"), most, s, left, e)
        case Nil{} _n <> _ns:
          none_some(Taken(_x => None{}, s, left), left, e)
        case _d <> _ds _:
          none_some(Taken(_x => None{}, s, left), left, e)
