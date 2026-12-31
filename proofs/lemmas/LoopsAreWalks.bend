# each loop of src/http.bend gives what the walk it stands for gives
import Base
import ../../src/http.bend as Http

# what a cut found after `before` has been passed (the last first)
def under(before: String, c: Http.Cut) -> Http.Cut:
  match before:
    case SNil{}:
      c
    case SCon{h, r}:
      under(r, Http.divide.push(h, c))

law under_none:
  for before: String
  {under(before, Http.NoCut{}) == Http.NoCut{} : Http.Cut}

def under_none(before):
  match before:
    case SNil{}:
      {==}
    case SCon{h, r}:
      under_none(r)

law under_cut:
  for before: String
  for b: String
  for +after: String
  {under(before, Http.Cut{b, after}) == Http.Cut{Http.rev.onto(before, b), after}
    : Http.Cut}

def under_cut(before, b, after):
  match before:
    case SNil{}:
      {==}
    case SCon{h, r}:
      under_cut(r, SCon{h, b}, after)

# the loop of a divide is the walk, under what has been passed
law divide_loop:
  for s: String
  for +pat: String
  for +n: Nat
  for before: String
  {Http.divide.loop(s, pat, n, before)
    == under(before, Http.divide.go(s, pat, n)) : Http.Cut}

law divide_on:
  for here: Bool
  for +h: Char
  for +t: String
  for +pat: String
  for +n: Nat
  for before: String
  for ih: @b: String -> {Http.divide.loop(t, pat, n, b)
    == under(b, Http.divide.go(t, pat, n)) : Http.Cut}
  {Http.divide.on(here, h, t, n, before, b => Http.divide.loop(t, pat, n, b))
    == under(before, Http.divide.step(here, h, t, n,
      _u => Http.divide.go(t, pat, n))) : Http.Cut}

def divide_on(here, h, t, pat, n, before, ih):
  match here:
    case True{}:
      Equal.sym(Http.Cut,
        under(before, Http.Cut{"", String.drop(SCon{h, t}, n)}),
        Http.Cut{Http.rev.onto(before, ""), String.drop(SCon{h, t}, n)},
        under_cut(before, "", String.drop(SCon{h, t}, n)))
    case False{}:
      ih(SCon{h, before})

def divide_loop(s, pat, n, before):
  match s:
    case SNil{}:
      Equal.sym(Http.Cut, under(before, Http.NoCut{}), Http.NoCut{},
        under_none(before))
    case SCon{+h, +t}:
      divide_on(String.starts_with(SCon{h, t}, pat), h, t, pat, n, before,
        b => divide_loop(t, pat, n, b))

law divide:
  for s: String
  for +pat: String
  {Http.divide(s, pat) == Http.divide.go(s, pat, String.length(pat))
    : Http.Cut}

def divide(s, pat):
  divide_loop(s, pat, String.length(pat), "")

# the first piece of a split, one character further in
law first_fin:
  for +h: Char
  for cut: Bool
  for r: List<&2, String>
  {Http.first(String.split.fin(h, r, cut))
    == Bool.pick(String, cut, "", SCon{h, Http.first(r)}) : String}

def first_fin(h, cut, r):
  match cut:
    case True{}:
      {==}
    case False{}:
      match r:
        case []:
          {==}
        case x <> y:
          {==}

law upto_loop:
  for s: String
  for +sep: Char
  for before: String
  {Http.upto.loop(s, sep, before)
    == Http.rev.onto(before, Http.first(String.split(s, sep))) : String}

law upto_on:
  for here: Bool
  for +h: Char
  for +t: String
  for +sep: Char
  for +before: String
  for ih: @b: String -> {Http.upto.loop(t, sep, b)
    == Http.rev.onto(b, Http.first(String.split(t, sep))) : String}
  {Http.upto.on(here, h, before, b => Http.upto.loop(t, sep, b))
    == Http.rev.onto(before, Bool.pick(String, here, "",
      SCon{h, Http.first(String.split(t, sep))})) : String}

def upto_on(here, h, t, sep, before, ih):
  match here:
    case True{}:
      {==}
    case False{}:
      ih(SCon{h, before})

def upto_loop(s, sep, before):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %Equal.sym(String,
        Http.first(String.split.fin(h, String.split(t, sep),
          Char.is_eq(h, sep))),
        Bool.pick(String, Char.is_eq(h, sep), "",
          SCon{h, Http.first(String.split(t, sep))}),
        first_fin(h, Char.is_eq(h, sep), String.split(t, sep)))
        : {Http.upto.on(Char.is_eq(h, sep), h, before,
          b => Http.upto.loop(t, sep, b)) == Http.rev.onto(before, _) : String}
      upto_on(Char.is_eq(h, sep), h, t, sep, before,
        b => upto_loop(t, sep, b))

law upto:
  for s: String
  for +sep: Char
  {Http.upto.loop(s, sep, "") == Http.first(String.split(s, sep)) : String}

def upto(s, sep):
  upto_loop(s, sep, "")

law chunks_loop:
  for fuel: Nat
  for c: Http.Cut
  for read: List<&2, String>
  {Http.chunks.loop(fuel, c, read)
    == Http.chunks.join(read, Http.chunks(fuel, c)) : String}

law chunks_on:
  for +after: String
  for +n: Nat
  for +read: List<&2, String>
  for zero: Bool
  for +f: Nat
  for ih: @r: List<&2, String> -> {Http.chunks.loop(f,
    Http.divide(Http.octs.drop(after, Nat.add(n, 2n)), "\r\n"), r)
    == Http.chunks.join(r, Http.chunks(f,
      Http.divide(Http.octs.drop(after, Nat.add(n, 2n)), "\r\n"))) : String}
  {Http.chunks.on(after, n, read, zero,
    r => Http.chunks.loop(f,
      Http.divide(Http.octs.drop(after, Nat.add(n, 2n)), "\r\n"), r))
    == Http.chunks.join(read, Http.chunks.more(n, after,
      _u => Http.chunks(f,
        Http.divide(Http.octs.drop(after, Nat.add(n, 2n)), "\r\n")),
      zero)) : String}

def chunks_on(after, n, read, zero, f, ih):
  match zero:
    case True{}:
      {==}
    case False{}:
      ih(Http.octs.take(after, n) <> read)

def chunks_loop(fuel, c, read):
  match fuel:
    case 0n:
      {==}
    case 1n+ +f:
      match c:
        case Http.NoCut{}:
          {==}
        case Http.Cut{+before, +after}:
          chunks_on(after, Http.hexlen(before), read,
            Nat.is_eq(Http.hexlen(before), 0n), f,
            r => chunks_loop(f, Http.divide(Http.octs.drop(after,
              Nat.add(Http.hexlen(before), 2n)), "\r\n"), r))

# the walk said to be the divide, for a proof made of the walk
law walk:
  for +s: String
  for +pat: String
  {Http.divide.go(s, pat, String.length(pat)) == Http.divide(s, pat)
    : Http.Cut}

def walk(s, pat):
  Equal.sym(Http.Cut, Http.divide(s, pat),
    Http.divide.go(s, pat, String.length(pat)), divide(s, pat))

# a chunked body as `chunks` puts it together
law dechunk:
  for +s: String
  {Http.dechunk(s)
    == Http.chunks(String.length(s), Http.divide(s, "\r\n")) : String}

def dechunk(s):
  chunks_loop(String.length(s), Http.divide(s, "\r\n"), [])

# octets turned back onto a tail, the tail appended after
law rev_app:
  for a: String
  for b: String
  for +c: String
  {Http.rev.onto(a, b ++ c) == Http.rev.onto(a, b) ++ c : String}

def rev_app(a, b, c):
  match a:
    case SNil{}:
      {==}
    case SCon{h, r}:
      rev_app(r, SCon{h, b}, c)

# what was turned twice is in its own order again
law rev_rev:
  for f: String
  for d: String
  for +x: String
  {Http.rev.onto(Http.rev.onto(f, d), x) == Http.rev.onto(d, f ++ x) : String}

def rev_rev(f, d, x):
  match f:
    case SNil{}:
      {==}
    case SCon{c, r}:
      rev_rev(r, SCon{c, d}, x)

law trim_on:
  for colon: Bool
  for sp: Bool
  for +h: Char
  for +t: String
  for +held: String
  for +done: String
  for ih: @x: String -> @d: String -> {Http.name.trim(t, x, d)
    == Http.rev.onto(d, Http.name.tight(t, Http.rev.onto(x, ""))) : String}
  {Http.name.trim.on(colon, sp, h, t, held, done,
      x => d => Http.name.trim(t, x, d))
    == Http.rev.onto(done, Http.name.tight.step(colon, sp, h, t,
      Http.rev.onto(held, ""), r => Http.name.tight(t, r))) : String}

def trim_on(colon, sp, h, t, held, done, ih):
  match colon:
    case True{}:
      {==}
    case False{}:
      match sp:
        case True{}:
          %rev_app(held, "", SCon{h, ""})
            : {Http.name.trim(t, SCon{h, held}, done)
              == Http.rev.onto(done, Http.name.tight(t, _)) : String}
          ih(SCon{h, held})(done)
        case False{}:
          Equal.trans(String,
            Http.name.trim(t, "",
              SCon{h, Http.rev.onto(Http.rev.onto(held, ""), done)}),
            Http.rev.onto(Http.rev.onto(Http.rev.onto(held, ""), done),
              SCon{h, Http.name.tight(t, "")}),
            Http.rev.onto(done,
              Http.rev.onto(held, "") ++ SCon{h, Http.name.tight(t, "")}),
            ih("")(SCon{h, Http.rev.onto(Http.rev.onto(held, ""), done)}),
            rev_rev(Http.rev.onto(held, ""), done,
              SCon{h, Http.name.tight(t, "")}))

law trim_loop:
  for s: String
  for +held: String
  for +done: String
  {Http.name.trim(s, held, done)
    == Http.rev.onto(done, Http.name.tight(s, Http.rev.onto(held, "")))
    : String}

def trim_loop(s, held, done):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      trim_on(Char.is_eq(h, ':'), Http.blank(h), h, t, held, done,
        x => d => trim_loop(t, x, d))

# a line's name as the loop gives it
law trim:
  for line: String
  {Http.name.trim(line, "", "") == Http.name.tight(line, "") : String}

def trim(line):
  trim_loop(line, "", "")

law chop_on:
  for cr: Bool
  for +ch: Char
  for +tl: String
  for +done: String
  for ih: @d: String -> {Http.phrase.trim(tl, d)
    == Http.rev.onto(d, Http.phrase.chop(tl)) : String}
  {Http.phrase.trim.on(cr, ch, tl, done, d => Http.phrase.trim(tl, d))
    == Http.rev.onto(done,
      Http.phrase.chop.at(cr, ch, tl, _u => Http.phrase.chop(tl))) : String}

def chop_on(cr, ch, tl, done, ih):
  match cr tl:
    case True{} SNil{}:
      {==}
    case True{} SCon{x, xt}:
      ih(SCon{ch, done})
    case False{} _:
      ih(SCon{ch, done})

law chop_loop:
  for s: String
  for +done: String
  {Http.phrase.trim(s, done)
    == Http.rev.onto(done, Http.phrase.chop(s)) : String}

def chop_loop(s, done):
  match s:
    case SNil{}:
      {==}
    case SCon{+ch, +tl}:
      chop_on(Char.is_eq(ch, '\r'), ch, tl, done, d => chop_loop(tl, d))

# a reason phrase as the loop gives it
law chop:
  for s: String
  {Http.phrase.trim(s, "") == Http.phrase.chop(s) : String}

def chop(s):
  chop_loop(s, "")
