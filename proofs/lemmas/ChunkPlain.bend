# what today's cut at CR LF leaves before it holds no CR LF
import Base
import ../../src/http.bend as Http
import ./BaseEqualities.bend as M1
import ./LoopsAreWalks.bend as L
import ./ChunkLineRun.bend as Run
import ./ChunkLineWhole.bend as Whole

def before(r: Http.Cut, s: String) -> String:
  match r:
    case Http.NoCut{}:
      s
    case Http.Cut{b, _a}:
      b

def lf(s: String) -> Bool:
  String.starts_with(s, "\n")

# before the cut there is no CR LF, and it starts with an LF only as the text
# does
def good(+r: Http.Cut, +s: String) -> Bool:
  Bool.and(Run.plain(before(r, s)),
    Bool.or(lf(s), Bool.not(lf(before(r, s)))))

law either:
  for x: Bool
  {Bool.or(x, Bool.not(x)) == True{} : Bool}

def either(x):
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# what a text starts with is what a longer one of the same head does
law lf.head:
  for +c: Char
  for +t: String
  {lf(SCon{c, t}) == Char.is_eq(c, '\n') : Bool}

def lf.head(c, t):
  Whole.nil.if(t, Char.is_eq(c, '\n'))

law both:
  for a: Bool
  for b: Bool
  for ea: {a == True{} : Bool}
  for eb: {b == True{} : Bool}
  {Bool.and(a, b) == True{} : Bool}

def both(a, b, ea, eb):
  match a:
    case True{}:
      eb
    case False{}:
      ea

law follow:
  for x: Bool
  for y: Bool
  for z: Bool
  for e1: {Bool.not(Bool.and(x, y)) == True{} : Bool}
  for e2: {Bool.or(y, Bool.not(z)) == True{} : Bool}
  {Bool.not(Bool.and(x, z)) == True{} : Bool}

def follow(x, y, z, e1, e2):
  match x y z:
    case False{} _ _:
      {==}
    case True{} True{} _:
      M1.eq.bit.absurd(&2, {Bool.not(z) == True{} : Bool}, e1)
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      e2

law head.same:
  for +c: Char
  for +t: String
  for +w: String
  {Bool.or(lf(SCon{c, t}), Bool.not(lf(SCon{c, w}))) == True{} : Bool}

def head.same(c, t, w):
  +x = Char.is_eq(c, '\n')
  %Equal.sym(Bool, lf(SCon{c, t}), x, lf.head(c, t))
    : {Bool.or(_, Bool.not(lf(SCon{c, w}))) == True{} : Bool}
  %Equal.sym(Bool, lf(SCon{c, w}), x, lf.head(c, w))
    : {Bool.or(x, Bool.not(_)) == True{} : Bool}
  either(x)

# one character put back in front
law push:
  for r: Http.Cut
  for +c: Char
  for +t: String
  for +e: {Bool.not(Bool.and(Char.is_eq(c, '\r'), lf(t))) == True{} : Bool}
  for +g: {good(r, t) == True{} : Bool}
  {good(Http.divide.push(c, r), SCon{c, t}) == True{} : Bool}

def push(r, c, t, e, g):
  match r:
    case Http.NoCut{}:
      both(Run.plain(SCon{c, t}), Bool.or(lf(SCon{c, t}),
        Bool.not(lf(SCon{c, t}))),
        both(Bool.not(Bool.and(Char.is_eq(c, '\r'), lf(t))), Run.plain(t), e,
          M1.eq.and.left(Run.plain(t), Bool.or(lf(t), Bool.not(lf(t))), g)),
        head.same(c, t, t))
    case Http.Cut{+b, +a}:
      both(Run.plain(SCon{c, b}), Bool.or(lf(SCon{c, t}),
        Bool.not(lf(SCon{c, b}))),
        both(Bool.not(Bool.and(Char.is_eq(c, '\r'), lf(b))), Run.plain(b),
          follow(Char.is_eq(c, '\r'), lf(t), lf(b), e,
            M1.eq.and.right(Run.plain(b), Bool.or(lf(t), Bool.not(lf(b))), g)),
          M1.eq.and.left(Run.plain(b), Bool.or(lf(t), Bool.not(lf(b))), g)),
        head.same(c, t, b))

law no.crlf:
  for x: Bool
  for +t: String
  for e: {False{} == String.starts_with.go.if("\n", t, x) : Bool}
  {Bool.not(Bool.and(x, lf(t))) == True{} : Bool}

def no.crlf(x, t, e):
  match x:
    case False{}:
      {==}
    case True{}:
      Equal.cong(Bool, Bool, v => Bool.not(v), lf(t), False{},
        Equal.sym(Bool, False{}, lf(t), e))

law head.none:
  for +c: Char
  for +t: String
  {Bool.or(lf(SCon{c, t}), True{}) == True{} : Bool}

def head.none(c, t):
  Run.or_true(lf(SCon{c, t}))

law step:
  for here: Bool
  for +c: Char
  for +t: String
  for +eh: {here == String.starts_with(SCon{c, t}, "\r\n") : Bool}
  for +g: {good(Http.divide.go(t, "\r\n", 2n), t) == True{} : Bool}
  {good(Http.divide.step(here, c, t, 2n,
    _u => Http.divide.go(t, "\r\n", 2n)), SCon{c, t}) == True{} : Bool}

def step(here, c, t, eh, g):
  match here:
    case True{}:
      head.none(c, t)
    case False{}:
      push(Http.divide.go(t, "\r\n", 2n), c, t,
        no.crlf(Char.is_eq(c, '\r'), t, eh), g)

law walk:
  for s: String
  {good(Http.divide.go(s, "\r\n", 2n), s) == True{} : Bool}

def walk(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      step(String.starts_with(SCon{c, t}, "\r\n"), c, t, {==}, walk(t))

# LAW: a line cut off at its CR LF is plain, and so is a text with none
law cut:
  for +s: String
  {Run.plain(before(Http.divide(s, "\r\n"), s)) == True{} : Bool}

def cut(s):
  +r = Http.divide.go(s, "\r\n", 2n)
  %Equal.sym(Http.Cut, Http.divide(s, "\r\n"), r, L.divide(s, "\r\n"))
    : {Run.plain(before(_, s)) == True{} : Bool}
  M1.eq.and.left(Run.plain(before(r, s)),
    Bool.or(lf(s), Bool.not(lf(before(r, s)))), walk(s))
