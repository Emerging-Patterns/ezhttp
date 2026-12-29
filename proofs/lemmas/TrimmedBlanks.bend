# a text of no blanks, with blanks around it, trims to itself; a comma list
# splits where it was joined
import Base
import ../../src/http.bend as Http
import ../../laws/defs/CharacterAbsent.bend as D1
import ../../laws/defs/LastCoding.bend as D
import ./BaseEqualities.bend as M1

law app_nil:
  for x: String
  {x ++ "" == x : String}

def app_nil(x):
  match x:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, r => SCon{h, r}, t ++ "", t, app_nil(t))

# --- back to front ---

law go_acc:
  for a: String
  for +x: String
  for +y: String
  {String.reverse.go(a, x ++ y) == String.reverse.go(a, x) ++ y : String}

def go_acc(a, x, y):
  match a:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      go_acc(t, SCon{h, x}, y)

law go_app:
  for a: String
  for +b: String
  for +x: String
  {String.reverse.go(a ++ b, x) == String.reverse.go(b, String.reverse.go(a, x))
    : String}

def go_app(a, b, x):
  match a:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      go_app(t, b, SCon{h, x})

law go_go:
  for a: String
  for +x: String
  for +y: String
  {String.reverse.go(String.reverse.go(a, x), y) == String.reverse.go(x, a ++ y)
    : String}

def go_go(a, x, y):
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      go_go(t, SCon{h, x}, y)

# --- blanks stay blanks, items stay items ---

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

law go_blanks:
  for p: String
  for +x: String
  for +ep: {D.blanks(p) == True{} : Bool}
  for +ex: {D.blanks(x) == True{} : Bool}
  {D.blanks(String.reverse.go(p, x)) == True{} : Bool}

def go_blanks(p, x, ep, ex):
  match p:
    case SNil{}:
      ex
    case SCon{+h, +t}:
      go_blanks(t, SCon{h, x}, M1.eq.and.right(D.blank(h), D.blanks(t), ep),
        both(D.blank(h), D.blanks(x),
          M1.eq.and.left(D.blank(h), D.blanks(t), ep), ex))

law go_item:
  for p: String
  for +x: String
  for +ep: {D.item(p) == True{} : Bool}
  for +ex: {D.item(x) == True{} : Bool}
  {D.item(String.reverse.go(p, x)) == True{} : Bool}

def go_item(p, x, ep, ex):
  match p:
    case SNil{}:
      ex
    case SCon{+h, +t}:
      +here = Bool.not(Bool.or(D.blank(h), Bool.or(Char.is_eq(h, ','),
        Char.is_eq(h, '\r'))))
      go_item(t, SCon{h, x}, M1.eq.and.right(here, D.item(t), ep),
        both(here, D.item(x), M1.eq.and.left(here, D.item(t), ep), ex))

law go_some:
  for p: String
  for +h: Char
  for +t: String
  {String.is_empty(String.reverse.go(p, SCon{h, t})) == False{} : Bool}

def go_some(p, h, t):
  match p:
    case SNil{}:
      {==}
    case SCon{+a, b}:
      go_some(b, a, SCon{h, t})

# --- skipping ---

law skip_blanks:
  for p: String
  for +s: String
  for +ep: {D.blanks(p) == True{} : Bool}
  {Http.blanks.skip(p ++ s) == Http.blanks.skip(s) : String}

def skip_blanks(p, s, ep):
  match p:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      +rest = Http.blanks.skip(t ++ s)
      Equal.trans(String,
        Http.blanks.skip.step(D.blank(h), h, t ++ s, _u => rest), rest,
        Http.blanks.skip(s),
        Equal.cong(Bool, String,
          b => Http.blanks.skip.step(b, h, t ++ s, _u => rest), D.blank(h),
          True{}, M1.eq.and.left(D.blank(h), D.blanks(t), ep)),
        skip_blanks(t, s, M1.eq.and.right(D.blank(h), D.blanks(t), ep)))

# the first character of an item is no blank
law not_or:
  for a: Bool
  for b: Bool
  for e: {Bool.not(Bool.or(a, b)) == True{} : Bool}
  {a == False{} : Bool}

def not_or(a, b, e):
  match a:
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, e)
    case False{}:
      {==}

law skip_item:
  for x: String
  for +s: String
  for +ex: {D.item(x) == True{} : Bool}
  for en: {False{} == String.is_empty(x) : Bool}
  {Http.blanks.skip(x ++ s) == x ++ s : String}

def skip_item(x, s, ex, en):
  match x:
    case SNil{}:
      M1.eq.bit.absurd(&2, {Http.blanks.skip(s) == s : String}, en)
    case SCon{+h, +t}:
      +other = Bool.or(Char.is_eq(h, ','), Char.is_eq(h, '\r'))
      +rest = Http.blanks.skip(t ++ s)
      Equal.cong(Bool, String,
        b => Http.blanks.skip.step(b, h, t ++ s, _u => rest), D.blank(h),
        False{}, not_or(D.blank(h), other,
          M1.eq.and.left(Bool.not(Bool.or(D.blank(h), other)), D.item(t), ex)))

law skip_item_bare:
  for +x: String
  for +ex: {D.item(x) == True{} : Bool}
  for +en: {False{} == String.is_empty(x) : Bool}
  {Http.blanks.skip(x) == x : String}

def skip_item_bare(x, ex, en):
  %app_nil(x) : {Http.blanks.skip(_) == _ : String}
  skip_item(x, "", ex, en)

# --- an item back to front ---

law rev_some:
  for x: String
  for en: {False{} == String.is_empty(x) : Bool}
  {False{} == String.is_empty(String.reverse(x)) : Bool}

def rev_some(x, en):
  match x:
    case SNil{}:
      en
    case SCon{+h, t}:
      Equal.sym(Bool, String.is_empty(String.reverse.go(t, SCon{h, ""})),
        False{}, go_some(t, h, ""))

# blanks, then an item back to front: the blanks go
law skip_rev:
  for +b: String
  for +x: String
  for +eb: {D.blanks(b) == True{} : Bool}
  for +ex: {D.item(x) == True{} : Bool}
  for +en: {False{} == String.is_empty(x) : Bool}
  {String.reverse(Http.blanks.skip(b ++ String.reverse(x))) == x : String}

def skip_rev(b, x, eb, ex, en):
  +r = String.reverse(x)
  Equal.trans(String, String.reverse(Http.blanks.skip(b ++ r)),
    String.reverse(Http.blanks.skip(r)), x,
    Equal.cong(String, String, s => String.reverse(s),
      Http.blanks.skip(b ++ r), Http.blanks.skip(r), skip_blanks(b, r, eb)),
    Equal.trans(String, String.reverse(Http.blanks.skip(r)),
      String.reverse(r), x,
      Equal.cong(String, String, s => String.reverse(s), Http.blanks.skip(r), r,
        skip_item_bare(r, go_item(x, "", ex, {==}), rev_some(x, en))),
      Equal.trans(String, String.reverse(r), x ++ "", x, go_go(x, "", ""),
        app_nil(x))))

# the back of an item with blanks after it, then more text before
law rev_tail:
  for +x: String
  for +q: String
  {String.reverse(x ++ q) == String.reverse(q) ++ String.reverse(x) : String}

def rev_tail(x, q):
  Equal.trans(String, String.reverse(x ++ q),
    String.reverse.go(q, String.reverse(x)),
    String.reverse(q) ++ String.reverse(x), go_app(x, q, ""),
    go_acc(q, "", String.reverse(x)))

# --- the trims ---

law trim_item:
  for +p: String
  for +x: String
  for +q: String
  for +ep: {D.blanks(p) == True{} : Bool}
  for +ex: {D.item(x) == True{} : Bool}
  for +en: {False{} == String.is_empty(x) : Bool}
  for +eq: {D.blanks(q) == True{} : Bool}
  {Http.blanks.trim(p ++ (x ++ q)) == x : String}

def trim_item(p, x, q, ep, ex, en, eq):
  Equal.trans(String, Http.blanks.trim(p ++ (x ++ q)), Http.blanks.cut(x ++ q),
    x,
    Equal.cong(String, String, s => Http.blanks.cut(s),
      Http.blanks.skip(p ++ (x ++ q)), x ++ q,
      Equal.trans(String, Http.blanks.skip(p ++ (x ++ q)),
        Http.blanks.skip(x ++ q), x ++ q, skip_blanks(p, x ++ q, ep),
        skip_item(x, q, ex, en))),
    Equal.trans(String, Http.blanks.cut(x ++ q),
      String.reverse(Http.blanks.skip(String.reverse(q) ++ String.reverse(x))),
      x,
      Equal.cong(String, String, s => String.reverse(Http.blanks.skip(s)),
        String.reverse(x ++ q), String.reverse(q) ++ String.reverse(x),
        rev_tail(x, q)),
      skip_rev(String.reverse(q), x, go_blanks(q, "", eq, {==}), ex, en)))

law trim_blanks:
  for +p: String
  for +ep: {D.blanks(p) == True{} : Bool}
  {Http.blanks.trim(p) == "" : String}

def trim_blanks(p, ep):
  Equal.trans(String, Http.blanks.trim(p), Http.blanks.trim(p ++ ""), "",
    Equal.cong(String, String, s => Http.blanks.trim(s), p, p ++ "",
      Equal.sym(String, p ++ "", p, app_nil(p))),
    Equal.cong(String, String, s => Http.blanks.cut(s),
      Http.blanks.skip(p ++ ""), "", skip_blanks(p, "", ep)))

law value_item:
  for +p: String
  for +x: String
  for +q: String
  for +ep: {D.blanks(p) == True{} : Bool}
  for +ex: {D.item(x) == True{} : Bool}
  for +en: {False{} == String.is_empty(x) : Bool}
  for +eq: {D.blanks(q) == True{} : Bool}
  {Http.field.value(p ++ (x ++ (q ++ "\r"))) == x : String}

def value_item(p, x, q, ep, ex, en, eq):
  +s = x ++ (q ++ "\r")
  +back = String.reverse(q) ++ String.reverse(x)
  Equal.trans(String, Http.field.value(p ++ s),
    String.reverse(Http.blanks.skip(Http.line.end(String.reverse(s)))), x,
    Equal.cong(String, String,
      z => String.reverse(Http.blanks.skip(Http.line.end(String.reverse(z)))),
      Http.blanks.skip(p ++ s), s,
      Equal.trans(String, Http.blanks.skip(p ++ s), Http.blanks.skip(s), s,
        skip_blanks(p, s, ep), skip_item(x, q ++ "\r", ex, en))),
    Equal.trans(String,
      String.reverse(Http.blanks.skip(Http.line.end(String.reverse(s)))),
      String.reverse(Http.blanks.skip(back)), x,
      Equal.cong(String, String,
        z => String.reverse(Http.blanks.skip(Http.line.end(z))),
        String.reverse(s), SCon{'\r', back},
        Equal.trans(String, String.reverse(s),
          String.reverse(q ++ "\r") ++ String.reverse(x), SCon{'\r', back},
          rev_tail(x, q ++ "\r"),
          Equal.cong(String, String, z => z ++ String.reverse(x),
            String.reverse(q ++ "\r"), SCon{'\r', String.reverse(q)},
            go_app(q, "\r", "")))),
      skip_rev(String.reverse(q), x, go_blanks(q, "", eq, {==}), ex, en)))

# --- a comma list ---

# whether a list has an item
def some(ps: List<&2, String>) -> Bool:
  match ps:
    case []:
      False{}
    case h <> t:
      True{}

law push_some:
  for +c: Char
  for ps: List<&2, String>
  {some(String.split.push(c, ps)) == True{} : Bool}

def push_some(c, ps):
  match ps:
    case []:
      {==}
    case h <> t:
      {==}

law fin_some:
  for +c: Char
  for +ps: List<&2, String>
  for b: Bool
  {some(String.split.fin(c, ps, b)) == True{} : Bool}

def fin_some(c, ps, b):
  match b:
    case True{}:
      {==}
    case False{}:
      push_some(c, ps)

law split_some:
  for s: String
  for +c: Char
  {some(String.split(s, c)) == True{} : Bool}

def split_some(s, c):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      fin_some(h, String.split(t, c), Char.is_eq(h, c))

law push_app:
  for +c: Char
  for ps: List<&2, String>
  for +qs: List<&2, String>
  for e: {some(ps) == True{} : Bool}
  {String.split.push(c, List.append(&2, String, ps, qs))
    == List.append(&2, String, String.split.push(c, ps), qs)
    : List<&2, String>}

def push_app(c, ps, qs, e):
  match ps:
    case []:
      M1.eq.bit.absurd(&2, {String.split.push(c, qs)
        == SCon{c, ""} <> qs : List<&2, String>}, e)
    case h <> t:
      {==}

law fin_app:
  for +c: Char
  for +ps: List<&2, String>
  for +qs: List<&2, String>
  for b: Bool
  for e: {some(ps) == True{} : Bool}
  {String.split.fin(c, List.append(&2, String, ps, qs), b)
    == List.append(&2, String, String.split.fin(c, ps, b), qs)
    : List<&2, String>}

def fin_app(c, ps, qs, b, e):
  match b:
    case True{}:
      {==}
    case False{}:
      push_app(c, ps, qs, e)

# two texts joined by a separator split into the pieces of both
law split_join:
  for v: String
  for +c: Char
  for +w: String
  {String.split(v ++ SCon{c, w}, c)
    == List.append(&2, String, String.split(v, c), String.split(w, c))
    : List<&2, String>}

def split_join(v, c, w):
  match v:
    case SNil{}:
      Equal.cong(Bool, List<&2, String>,
        b => String.split.fin(c, String.split(w, c), b), Char.is_eq(c, c),
        True{}, M1.eq.char_eq_self(c))
    case SCon{+h, +t}:
      +vs = String.split(t, c)
      +ws = String.split(w, c)
      +b = Char.is_eq(h, c)
      Equal.trans(List<&2, String>,
        String.split.fin(h, String.split(t ++ SCon{c, w}, c), b),
        String.split.fin(h, List.append(&2, String, vs, ws), b),
        List.append(&2, String, String.split.fin(h, vs, b), ws),
        Equal.cong(List<&2, String>, List<&2, String>,
          r => String.split.fin(h, r, b), String.split(t ++ SCon{c, w}, c),
          List.append(&2, String, vs, ws), split_join(t, c, w)),
        fin_app(h, vs, ws, b, split_some(t, c)))
