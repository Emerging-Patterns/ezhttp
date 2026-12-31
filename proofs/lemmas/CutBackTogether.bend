# a text cut at a pattern: the two halves around the pattern are the text,
# and the cut is at the same place whatever comes after it
import Base
import ./LoopsAreWalks.bend as L
import ../../src/http.bend as Http
import ../JoinedPiecesAreText.bend as J
import ./DropNothing.bend as Drop
import ./BaseEqualities.bend as M1
import ./EqualMeansOne.bend as One
import ./NatOrder.bend as M3
import ./WalksOverAppendedText.bend as W

# what stands before a cut
def before(c: Http.Cut) -> String:
  match c:
    case Http.NoCut{}:
      ""
    case Http.Cut{x, y}:
      x

# and after it
def after(c: Http.Cut) -> String:
  match c:
    case Http.NoCut{}:
      ""
    case Http.Cut{x, y}:
      y

law drop_prefix:
  for p: String
  for +z: String
  {String.drop(p ++ z, String.length(p)) == z : String}

def drop_prefix(p, z):
  match p:
    case SNil{}:
      Drop.eq.drop_zero(z)
    case SCon{h, t}:
      drop_prefix(t, z)

law sw_back.arm:
  for +x: Char
  for +xt: String
  for +y: Char
  for +yt: String
  for c: Bool
  for +ec: {c == Char.is_eq(x, y) : Bool}
  for e: {True{} == String.starts_with.go.if(yt, xt, c) : Bool}
  for ih: @e2: {True{} == String.starts_with(xt, yt) : Bool} ->
    {yt ++ String.drop(xt, String.length(yt)) == xt : String}
  {SCon{y, yt ++ String.drop(xt, String.length(yt))} == SCon{x, xt} : String}

def sw_back.arm(x, xt, y, yt, c, ec, e, ih):
  match c:
    case False{}:
      M1.eq.bit.absurd(&2, {SCon{y, yt ++ String.drop(xt, String.length(yt))}
        == SCon{x, xt} : String}, Equal.sym(Bool, True{}, False{}, e))
    case True{}:
      %One.char_eq_true(x, y, Equal.sym(Bool, True{}, Char.is_eq(x, y), ec))
        : {SCon{_, yt ++ String.drop(xt, String.length(yt))} == SCon{x, xt}
          : String}
      Equal.cong(String, String, r => SCon{x, r},
        yt ++ String.drop(xt, String.length(yt)), xt, ih(e))

# a text that starts with a pattern is the pattern and the rest
law sw_back:
  for s: String
  for p: String
  for e: {True{} == String.starts_with(s, p) : Bool}
  {p ++ String.drop(s, String.length(p)) == s : String}

def sw_back(s, p, e):
  match s p:
    case s SNil{}:
      Drop.eq.drop_zero(s)
    case SNil{} SCon{y, yt}:
      M1.eq.bit.absurd(&2, {SCon{y, yt ++ String.drop("", 1n+String.length(yt))}
        == "" : String}, Equal.sym(Bool, True{}, False{}, e))
    case SCon{+x, +xt} SCon{+y, +yt}:
      sw_back.arm(x, xt, y, yt, Char.is_eq(x, y), {==}, e,
        e2 => sw_back(xt, yt, e2))

# a text with the pattern at its end is as long as it at least
law end_long:
  for b: String
  for +p: String
  {False{} == Nat.is_lt(String.length(b ++ p), String.length(p)) : Bool}

def end_long(b, p):
  match b:
    case SNil{}:
      Equal.sym(Bool, Nat.is_lt(String.length(p), String.length(p)), False{},
        M3.lt_self(String.length(p)))
    case SCon{h, +t}:
      Equal.sym(Bool, Nat.is_lt(1n+String.length(t ++ p), String.length(p)),
        False{}, W.lt_succ(String.length(t ++ p), String.length(p),
          end_long(t, p)))

# --- the two halves are the text ---

# the halves of a cut around its pattern
def back(c: Http.Cut, +p: String) -> String:
  match c:
    case Http.NoCut{}:
      ""
    case Http.Cut{x, y}:
      x ++ (p ++ y)

law back_push:
  for +h: Char
  for +p: String
  for +t: String
  for r: Http.Cut
  for e: {True{} == W.cut.is(Http.divide.push(h, r)) : Bool}
  for ih: @e2: {True{} == W.cut.is(r) : Bool} -> {back(r, p) == t : String}
  {back(Http.divide.push(h, r), p) == SCon{h, t} : String}

def back_push(h, p, t, r, e, ih):
  match r:
    case Http.NoCut{}:
      M1.eq.bit.absurd(&2, {"" == SCon{h, t} : String},
        Equal.sym(Bool, True{}, False{}, e))
    case Http.Cut{+x, +y}:
      Equal.cong(String, String, s => SCon{h, s}, x ++ (p ++ y), t, ih({==}))

law cut_back.arm:
  for +h: Char
  for +t: String
  for +p: String
  for c: Bool
  for +ec: {c == String.starts_with(SCon{h, t}, p) : Bool}
  for e: {True{} == W.cut.is(Http.divide.step(c, h, t, String.length(p),
    _u => Http.divide.go(t, p, String.length(p)))) : Bool}
  for ih: @e2: {True{} == W.cut.is(Http.divide.go(t, p, String.length(p)))
    : Bool} -> {back(Http.divide.go(t, p, String.length(p)), p) == t : String}
  {back(Http.divide.step(c, h, t, String.length(p),
    _u => Http.divide.go(t, p, String.length(p))), p) == SCon{h, t} : String}

def cut_back.arm(h, t, p, c, ec, e, ih):
  match c:
    case True{}:
      sw_back(SCon{h, t}, p, ec)
    case False{}:
      back_push(h, p, t, Http.divide.go(t, p, String.length(p)), e, ih)

# a text cut at a pattern is what stands before it, the pattern, and what
# stands after it
law cut_back.go:
  for s: String
  for +p: String
  for e: {True{} == W.cut.is(Http.divide.go(s, p, String.length(p))) : Bool}
  {back(Http.divide.go(s, p, String.length(p)), p) == s : String}

def cut_back.go(s, p, e):
  match s:
    case SNil{}:
      M1.eq.bit.absurd(&2, {"" == "" : String},
        Equal.sym(Bool, True{}, False{}, e))
    case SCon{+h, +t}:
      cut_back.arm(h, t, p, String.starts_with(SCon{h, t}, p), {==}, e,
        e2 => cut_back.go(t, p, e2))

law cut_back:
  for +s: String
  for +p: String
  for e: {True{} == W.cut.is(Http.divide(s, p)) : Bool}
  {back(Http.divide(s, p), p) == s : String}

def cut_back(s, p, e):
  %L.walk(s, p) : {back(_, p) == s : String}
  cut_back.go(s, p, Equal.trans(Bool, True{}, W.cut.is(Http.divide(s, p)),
    W.cut.is(Http.divide.go(s, p, String.length(p))), e,
    Equal.cong(Http.Cut, Bool, c => W.cut.is(c), Http.divide(s, p),
      Http.divide.go(s, p, String.length(p)), L.divide(s, p))))

# --- the cut is there whatever comes after it ---

# a pattern that is not at the front of a text that has it further on is not
# there with something else after it either
law not_yet:
  for +h: Char
  for +b: String
  for +p: String
  for +a: String
  for +z: String
  for e: {False{} == String.starts_with(SCon{h, b ++ (p ++ a)}, p) : Bool}
  {String.starts_with(SCon{h, b ++ (p ++ z)}, p) == False{} : Bool}

def not_yet(h, b, p, a, z, e):
  +q = {SCon{h, b ++ p} : String}
  +long = end_long(SCon{h, b}, p)
  %J.app_assoc(b, p, z) : {String.starts_with(SCon{h, _}, p) == False{} : Bool}
  Equal.trans(Bool, String.starts_with(q ++ z, p), String.starts_with(q, p),
    False{}, W.sw_long(q, p, z, long),
    Equal.trans(Bool, String.starts_with(q, p), String.starts_with(q ++ a, p),
      False{}, Equal.sym(Bool, String.starts_with(q ++ a, p),
        String.starts_with(q, p), W.sw_long(q, p, a, long)),
      Equal.trans(Bool, String.starts_with(q ++ a, p),
        String.starts_with(SCon{h, b ++ (p ++ a)}, p), False{},
        Equal.cong(String, Bool, s => String.starts_with(SCon{h, s}, p),
          (b ++ p) ++ a, b ++ (p ++ a), J.app_assoc(b, p, a)),
        Equal.sym(Bool, False{},
          String.starts_with(SCon{h, b ++ (p ++ a)}, p), e))))

law cut_here.first:
  for +p0: Char
  for +pt: String
  for +z: String
  {Http.divide.go(SCon{p0, pt ++ z}, SCon{p0, pt}, 1n+String.length(pt))
    == Http.Cut{"", z} : Http.Cut}

def cut_here.first(p0, pt, z):
  +p = {SCon{p0, pt} : String}
  %Equal.sym(Bool, String.starts_with(p ++ z, p), True{},
    M1.eq.starts_append(p, z))
    : {Http.divide.step(_, p0, pt ++ z, String.length(p),
      _u => Http.divide.go(pt ++ z, p, String.length(p)))
      == Http.Cut{"", z} : Http.Cut}
  Equal.cong(String, Http.Cut, s => Http.Cut{"", s},
    String.drop(p ++ z, String.length(p)), z, drop_prefix(p, z))

law cut_here.push:
  for +h: Char
  for +t: String
  for +p: String
  for +z: String
  for r: Http.Cut
  for +er: {r == Http.divide.go(t, p, String.length(p)) : Http.Cut}
  for +ec: {False{} == String.starts_with(SCon{h, t}, p) : Bool}
  for e: {True{} == W.cut.is(Http.divide.push(h, r)) : Bool}
  for ih: @e2: {True{} == W.cut.is(r) : Bool} ->
    {Http.divide.go(before(r) ++ (p ++ z), p, String.length(p))
      == Http.Cut{before(r), z} : Http.Cut}
  {Http.divide.go(before(Http.divide.push(h, r)) ++ (p ++ z), p,
    String.length(p)) == Http.Cut{before(Http.divide.push(h, r)), z} : Http.Cut}

def cut_here.push(h, t, p, z, r, er, ec, e, ih):
  match r:
    case Http.NoCut{}:
      M1.eq.bit.absurd(&2, {Http.divide.go("" ++ (p ++ z), p, String.length(p))
        == Http.Cut{"", z} : Http.Cut}, Equal.sym(Bool, True{}, False{}, e))
    case Http.Cut{+b, +a}:
      +n = String.length(p)
      +whole = Equal.trans(String, b ++ (p ++ a), back(Http.divide.go(t, p, n), p),
        t, Equal.cong(Http.Cut, String, c => back(c, p), Http.Cut{b, a},
          Http.divide.go(t, p, n), er),
        cut_back.go(t, p, Equal.cong(Http.Cut, Bool, c => W.cut.is(c),
          Http.Cut{b, a}, Http.divide.go(t, p, n), er)))
      +no = Equal.trans(Bool, False{}, String.starts_with(SCon{h, t}, p),
        String.starts_with(SCon{h, b ++ (p ++ a)}, p), ec,
        Equal.cong(String, Bool, s => String.starts_with(SCon{h, s}, p), t,
          b ++ (p ++ a), Equal.sym(String, b ++ (p ++ a), t, whole)))
      %Equal.sym(Bool, String.starts_with(SCon{h, b ++ (p ++ z)}, p), False{},
        not_yet(h, b, p, a, z, no))
        : {Http.divide.step(_, h, b ++ (p ++ z), n,
          _u => Http.divide.go(b ++ (p ++ z), p, n)) == Http.Cut{SCon{h, b}, z}
          : Http.Cut}
      Equal.cong(Http.Cut, Http.Cut, c => Http.divide.push(h, c),
        Http.divide.go(b ++ (p ++ z), p, n), Http.Cut{b, z}, ih({==}))

law cut_here.arm:
  for +h: Char
  for +t: String
  for +p0: Char
  for +pt: String
  for +z: String
  for c: Bool
  for +ec: {c == String.starts_with(SCon{h, t}, SCon{p0, pt}) : Bool}
  for e: {True{} == W.cut.is(Http.divide.step(c, h, t, 1n+String.length(pt),
    _u => Http.divide.go(t, SCon{p0, pt}, 1n+String.length(pt)))) : Bool}
  for ih: @e2: {True{} == W.cut.is(Http.divide.go(t, SCon{p0, pt},
    1n+String.length(pt))) : Bool} ->
    {Http.divide.go(before(Http.divide.go(t, SCon{p0, pt},
      1n+String.length(pt))) ++ (SCon{p0, pt} ++ z), SCon{p0, pt},
      1n+String.length(pt)) == Http.Cut{before(Http.divide.go(t, SCon{p0, pt},
      1n+String.length(pt))), z} : Http.Cut}
  {Http.divide.go(before(Http.divide.step(c, h, t, 1n+String.length(pt),
    _u => Http.divide.go(t, SCon{p0, pt}, 1n+String.length(pt))))
    ++ (SCon{p0, pt} ++ z), SCon{p0, pt}, 1n+String.length(pt))
    == Http.Cut{before(Http.divide.step(c, h, t, 1n+String.length(pt),
      _u => Http.divide.go(t, SCon{p0, pt}, 1n+String.length(pt)))), z}
    : Http.Cut}

def cut_here.arm(h, t, p0, pt, z, c, ec, e, ih):
  match c:
    case True{}:
      cut_here.first(p0, pt, z)
    case False{}:
      cut_here.push(h, t, SCon{p0, pt}, z,
        Http.divide.go(t, SCon{p0, pt}, 1n+String.length(pt)), {==}, ec, e, ih)

# a text cut at a pattern is cut there with anything after the pattern
law cut_here.go:
  for s: String
  for +p0: Char
  for +pt: String
  for +z: String
  for e: {True{} == W.cut.is(Http.divide.go(s, SCon{p0, pt},
    1n+String.length(pt))) : Bool}
  {Http.divide.go(before(Http.divide.go(s, SCon{p0, pt},
    1n+String.length(pt))) ++ (SCon{p0, pt} ++ z), SCon{p0, pt},
    1n+String.length(pt)) == Http.Cut{before(Http.divide.go(s, SCon{p0, pt},
    1n+String.length(pt))), z} : Http.Cut}

def cut_here.go(s, p0, pt, z, e):
  match s:
    case SNil{}:
      M1.eq.bit.absurd(&2, {Http.divide.go("" ++ (SCon{p0, pt} ++ z),
        SCon{p0, pt}, 1n+String.length(pt)) == Http.Cut{"", z} : Http.Cut},
        Equal.sym(Bool, True{}, False{}, e))
    case SCon{+h, +t}:
      cut_here.arm(h, t, p0, pt, z, String.starts_with(SCon{h, t}, SCon{p0, pt}),
        {==}, e, e2 => cut_here.go(t, p0, pt, z, e2))

law cut_here:
  for +s: String
  for +p0: Char
  for +pt: String
  for +z: String
  for e: {True{} == W.cut.is(Http.divide(s, SCon{p0, pt})) : Bool}
  {Http.divide(before(Http.divide(s, SCon{p0, pt})) ++ (SCon{p0, pt} ++ z),
    SCon{p0, pt})
    == Http.Cut{before(Http.divide(s, SCon{p0, pt})), z} : Http.Cut}

def cut_here(s, p0, pt, z, e):
  +p = {SCon{p0, pt} : String}
  %L.walk(s, p)
    : {Http.divide(before(_) ++ (p ++ z), p) == Http.Cut{before(_), z}
      : Http.Cut}
  %L.walk(before(Http.divide.go(s, p, String.length(p))) ++ (p ++ z), p)
    : {_ == Http.Cut{before(Http.divide.go(s, p, String.length(p))), z}
      : Http.Cut}
  cut_here.go(s, p0, pt, z, Equal.trans(Bool, True{},
    W.cut.is(Http.divide(s, p)),
    W.cut.is(Http.divide.go(s, p, String.length(p))), e,
    Equal.cong(Http.Cut, Bool, c => W.cut.is(c), Http.divide(s, p),
      Http.divide.go(s, p, String.length(p)), L.divide(s, p))))

# --- the same, for the two halves by name ---

# a text cut in two is the halves around the pattern
law whole:
  for +raw: String
  for +p: String
  for +b: String
  for +a: String
  for +ec: {Http.Cut{b, a} == Http.divide(raw, p) : Http.Cut}
  {b ++ (p ++ a) == raw : String}

def whole(raw, p, b, a, ec):
  Equal.trans(String, b ++ (p ++ a), back(Http.divide(raw, p), p), raw,
    Equal.cong(Http.Cut, String, c => back(c, p), Http.Cut{b, a},
      Http.divide(raw, p), ec),
    cut_back(raw, p, Equal.cong(Http.Cut, Bool, c => W.cut.is(c),
      Http.Cut{b, a}, Http.divide(raw, p), ec)))

# and its first half is the first half with any second one
law again:
  for +raw: String
  for +p0: Char
  for +pt: String
  for +b: String
  for +a: String
  for +z: String
  for +ec: {Http.Cut{b, a} == Http.divide(raw, SCon{p0, pt}) : Http.Cut}
  {Http.divide(b ++ (SCon{p0, pt} ++ z), SCon{p0, pt}) == Http.Cut{b, z}
    : Http.Cut}

def again(raw, p0, pt, b, a, z, ec):
  +p = {SCon{p0, pt} : String}
  %Equal.sym(String, b, before(Http.divide(raw, p)),
    Equal.cong(Http.Cut, String, c => before(c), Http.Cut{b, a},
      Http.divide(raw, p), ec))
    : {Http.divide(_ ++ (p ++ z), p) == Http.Cut{_, z} : Http.Cut}
  cut_here(raw, p0, pt, z, Equal.cong(Http.Cut, Bool, c => W.cut.is(c),
    Http.Cut{b, a}, Http.divide(raw, p), ec))
