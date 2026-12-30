# proofs of laws/RequestLineIsThreeWords.bend
import Base
import ../src/http.bend as Http
import ../src/safe.bend as Safe
import ../laws/RequestLineIsThreeWords.bend as Laws
import ../laws/SplitAtCharacter.bend as Split
import ../laws/defs/CharacterAbsent.bend as Absent
import ../laws/defs/HeadRefused.bend as R
import ./SplitAtCharacter.bend as PSplit
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/HeadRefusals.bend as Ref
import ./lemmas/TrimmedBlanks.bend as Trim

def Laws.line_refused(start, ls, e):
  +v = Http.version.of(start)
  +hosts = Http.host.fault(v, Http.head.values(ls, "host"))
  +line = Http.fault.when(Bool.not(Http.line.ok(start)),
    "the request line is not a method, a target and an HTTP/1 version")
  +last = Http.fault.when(Nat.is_lt(1n, Http.coding.count(
    Http.head.values(ls, "transfer-encoding"))),
    "Transfer-Encoding has a coding beside chunked")
  Ref.refused_or(Http.fault.when(Http.head.unnamed(ls),
    "a header line is not a name, a colon and a value"),
    Http.fault.or(hosts, _v => Http.head.fault.more(String.split(start, ' '), v, ls)),
    Ref.refused_or(hosts, Http.head.fault.more(String.split(start, ' '), v, ls),
      Ref.refused_or(Http.coding.fault(String.eq(v, "HTTP/1.0"), ls),
        Http.fault.or(line, _v => last), Ref.refused_here(line, last,
          Equal.cong(Bool, Bool, b => R.refused(Http.fault.when(Bool.not(b),
            "the request line is not a method, a target and an HTTP/1 version")),
            Http.line.ok(start), False{}, e)))))

# --- its words ---

# a text with no space is one word
law whole:
  for +a: String
  for +e: {True{} == Absent.avoids(a, ' ') : Bool}
  {String.split(a, ' ') == [a] : List<&2, String>}

def whole(a, e):
  Split.split_whole(a, ' ', Equal.sym(Bool, True{}, Absent.avoids(a, ' '), e))

# a word before a space is the first of the words
law cut:
  for +a: String
  for +b: String
  for +e: {True{} == Absent.avoids(a, ' ') : Bool}
  {String.split(a ++ SCon{' ', b}, ' ') == a <> String.split(b, ' ')
    : List<&2, String>}

def cut(a, b, e):
  Split.split_cut(a, ' ', b,
    Equal.sym(Bool, True{}, Absent.avoids(a, ' '), e))

def Laws.line_three(method, target, version, em, et, ev):
  +rest = {target ++ SCon{' ', version} : String}
  %Equal.sym(List<&2, String>, String.split(method ++ SCon{' ', rest}, ' '),
    method <> String.split(rest, ' '), cut(method, rest, em)) :
    {Http.line.words(_) == Http.version.ok(Http.first(String.split(version,
      '\r'))) : Bool}
  %Equal.sym(List<&2, String>, String.split(rest, ' '),
    target <> String.split(version, ' '), cut(target, version, et)) :
    {Http.line.words(method <> _) == Http.version.ok(Http.first(
      String.split(version, '\r'))) : Bool}
  %Equal.sym(List<&2, String>, String.split(version, ' '), [version],
    whole(version, ev)) : {Http.line.words(method <> target <> _)
      == Http.version.ok(Http.first(String.split(version, '\r'))) : Bool}
  {==}

def Laws.line_two(a, b, ea, eb):
  %Equal.sym(List<&2, String>, String.split(a ++ SCon{' ', b}, ' '),
    a <> String.split(b, ' '), cut(a, b, ea)) :
    {Http.line.words(_) == False{} : Bool}
  %Equal.sym(List<&2, String>, String.split(b, ' '), [b], whole(b, eb)) :
    {Http.line.words(a <> _) == False{} : Bool}
  {==}

def Laws.line_one(a, ea):
  %Equal.sym(List<&2, String>, String.split(a, ' '), [a], whole(a, ea)) :
    {Http.line.words(_) == False{} : Bool}
  {==}

# whether a list has this many items at least
def many(n: Nat, xs: List<&2, String>) -> Bool:
  match n xs:
    case 0n _:
      True{}
    case 1n+_m Nil{}:
      False{}
    case 1n+m Con{_h, t}:
      many(m, t)

# one that has more has as many
law many_less:
  for +n: Nat
  for +xs: List<&2, String>
  for e: {many(1n+n, xs) == True{} : Bool}
  {many(n, xs) == True{} : Bool}

def many_less(n, xs, e):
  match n xs:
    case 0n _:
      {==}
    case 1n+_m Nil{}:
      e
    case 1n+m Con{_h, +t}:
      many_less(m, t, e)

# a list with something in it, put before another, makes it longer
law many_before:
  for +xs: List<&2, String>
  for +ys: List<&2, String>
  for +n: Nat
  for ex: {Trim.some(xs) == True{} : Bool}
  for +ey: {many(n, ys) == True{} : Bool}
  {many(1n+n, List.append(&2, String, xs, ys)) == True{} : Bool}

def many_before(xs, ys, n, ex, ey):
  match xs:
    case Nil{}:
      M1.eq.bit.absurd(&2, {many(1n+n, ys) == True{} : Bool}, ex)
    case Con{_h, Nil{}}:
      ey
    case Con{_h, Con{+k, +t}}:
      many_less(n, List.append(&2, String, k <> t, ys),
        many_before(k <> t, ys, n, {==}, ey))

# something is one item at least
law some_many:
  for +xs: List<&2, String>
  for e: {Trim.some(xs) == True{} : Bool}
  {many(1n, xs) == True{} : Bool}

def some_many(xs, e):
  match xs:
    case Nil{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, e)
    case Con{_h, _t}:
      {==}

# a text's words are as many as the list they are
law split_many:
  for +s: String
  for +ws: List<&2, String>
  for +n: Nat
  for same: {String.split(s, ' ') == ws : List<&2, String>}
  for +e: {many(n, ws) == True{} : Bool}
  {many(n, String.split(s, ' ')) == True{} : Bool}

def split_many(s, ws, n, same, e):
  %Equal.sym(List<&2, String>, String.split(s, ' '), ws, same) :
    {many(n, _) == True{} : Bool}
  e

# four words are not three
law four:
  for +ws: List<&2, String>
  for e: {many(4n, ws) == True{} : Bool}
  {Http.line.words(ws) == False{} : Bool}

def four(ws, e):
  match ws:
    case Con{_a, Con{_b, Con{_c, Con{_d, _t}}}}:
      {==}
    case Nil{}:
      {==}
    case Con{_a, Nil{}}:
      {==}
    case Con{_a, Con{_b, Nil{}}}:
      {==}
    case Con{+a, Con{+b, Con{+c, Nil{}}}}:
      M1.eq.bit.absurd(&2, {Http.line.words([a, b, c]) == False{} : Bool}, e)

def Laws.line_more(a, b, c, d):
  +cd = {c ++ SCon{' ', d} : String}
  +bcd = {b ++ SCon{' ', cd} : String}
  +ws = {String.split(cd, ' ') : List<&2, String>}
  +vs = {String.split(bcd, ' ') : List<&2, String>}
  +as = {String.split(a, ' ') : List<&2, String>}
  +bs = {String.split(b, ' ') : List<&2, String>}
  +cs = {String.split(c, ' ') : List<&2, String>}
  +ds = {String.split(d, ' ') : List<&2, String>}
  +two = many_before(cs, ds, 1n, Trim.split_some(c, ' '),
    some_many(ds, Trim.split_some(d, ' ')))
  +three = {many_before(bs, ws, 2n, Trim.split_some(b, ' '),
    split_many(cd, List.append(&2, String, cs, ds), 2n,
      Trim.split_join(c, ' ', d), two))
    : {many(3n, List.append(&2, String, bs, ws)) == True{} : Bool}}
  +all = many_before(as, vs, 3n, Trim.split_some(a, ' '),
    split_many(bcd, List.append(&2, String, bs, ws), 3n,
      Trim.split_join(b, ' ', cd), three))
  four(String.split(a ++ SCon{' ', bcd}, ' '),
    split_many(a ++ SCon{' ', bcd}, List.append(&2, String, as, vs), 4n,
      Trim.split_join(a, ' ', bcd), all))

# --- its version ---

def Laws.version_digit(_c):
  {==}

def Laws.version_long(_c, _d, _t):
  {==}

def Laws.version_other(v, e):
  Equal.cong(Bool, Bool, b => Safe.all.step(b,
    _u => Http.version.minor(String.drop(v, 7n))),
    String.starts_with(v, "HTTP/1."), False{}, e)
