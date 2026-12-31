# what src/headscan.bend's pass over a head says of the head's lines: for a
# head it reads, each line after the first is a token, a colon and a value
# that String.trim and Http.field.value read the same, and its fields are
# those lines' in order
import Base
import ../../src/http.bend as Http
import ../../src/safe.bend as Safe
import ../../src/next.bend as Next
import ../../src/headscan.bend as Scan
import ./BaseEqualities.bend as M1
import ./TrimmedBlanks.bend as Trim
import ./EqualMeansOne.bend as Eq

# --- texts ---

# a character's code
def code(c: Char) -> U32:
  match c:
    case Chr{x}:
      x

# spaces and tabs alone
def blanks(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{c, t}:
      Bool.and(Http.blank(c), blanks(t))

# characters a name may hold alone
def toks(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, t}:
      Bool.and(Scan.name.holds(c), toks(t))

# no CR and no LF
def clean(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, t}:
      Bool.and(Bool.not(Bool.or(U32.is_eq(c, 13), U32.is_eq(c, 10))), clean(t))

# whether a text starts with a character String.trim drops
def spaced(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{c, _t}:
      Char.is_space(c)

law assoc:
  for a: String
  for +b: String
  for +c: String
  {(a ++ b) ++ c == a ++ (b ++ c) : String}

def assoc(a, b, c):
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, x => SCon{h, x}, (t ++ b) ++ c, t ++ (b ++ c),
        assoc(t, b, c))

# one more character in front of what is read back to front
law rev_on:
  for +c: Char
  for +s: String
  {String.reverse(SCon{c, s}) == String.reverse(s) ++ SCon{c, ""} : String}

def rev_on(c, s):
  Trim.go_acc(s, "", SCon{c, ""})

law rev_rev:
  for +s: String
  {String.reverse(String.reverse(s)) == s : String}

def rev_rev(s):
  Equal.trans(String, String.reverse(String.reverse(s)), s ++ "", s,
    Trim.go_go(s, "", ""), Trim.app_nil(s))

law and_both:
  for a: Bool
  for b: Bool
  for ea: {a == True{} : Bool}
  for eb: {b == True{} : Bool}
  {Bool.and(a, b) == True{} : Bool}

def and_both(a, b, ea, eb):
  Trim.both(a, b, ea, eb)

law toks_go:
  for s: String
  for +acc: String
  for +es: {toks(s) == True{} : Bool}
  for +ea: {toks(acc) == True{} : Bool}
  {toks(String.reverse.go(s, acc)) == True{} : Bool}

def toks_go(s, acc, es, ea):
  match s:
    case SNil{}:
      ea
    case SCon{Chr{+c}, +t}:
      toks_go(t, SCon{Chr{c}, acc},
        M1.eq.and.right(Scan.name.holds(c), toks(t), es),
        and_both(Scan.name.holds(c), toks(acc),
          M1.eq.and.left(Scan.name.holds(c), toks(t), es), ea))

law clean_go:
  for s: String
  for +acc: String
  for +es: {clean(s) == True{} : Bool}
  for +ea: {clean(acc) == True{} : Bool}
  {clean(String.reverse.go(s, acc)) == True{} : Bool}

def clean_go(s, acc, es, ea):
  match s:
    case SNil{}:
      ea
    case SCon{Chr{+c}, +t}:
      +ok = Bool.not(Bool.or(U32.is_eq(c, 13), U32.is_eq(c, 10)))
      clean_go(t, SCon{Chr{c}, acc}, M1.eq.and.right(ok, clean(t), es),
        and_both(ok, clean(acc), M1.eq.and.left(ok, clean(t), es), ea))

law clean_skip.at:
  for b: Bool
  for +c: Char
  for +t: String
  for +e: {clean(SCon{c, t}) == True{} : Bool}
  for +ih: {clean(Http.blanks.skip(t)) == True{} : Bool}
  {clean(Http.blanks.skip.step(b, c, t, _u => Http.blanks.skip(t))) == True{}
    : Bool}

def clean_skip.at(b, c, t, e, ih):
  match b:
    case True{}:
      ih
    case False{}:
      e

law clean_tail:
  for c: Char
  for +t: String
  for e: {clean(SCon{c, t}) == True{} : Bool}
  {clean(t) == True{} : Bool}

def clean_tail(c, t, e):
  match c:
    case Chr{+x}:
      M1.eq.and.right(Bool.not(Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 10))),
        clean(t), e)

law clean_skip:
  for s: String
  for +e: {clean(s) == True{} : Bool}
  {clean(Http.blanks.skip(s)) == True{} : Bool}

def clean_skip(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      clean_skip.at(Http.blank(c), c, t, e, clean_skip(t, clean_tail(c, t, e)))

# --- what a character that is no CR or LF is ---

law not_true:
  for b: Bool
  for e: {Bool.not(b) == True{} : Bool}
  {b == False{} : Bool}

def not_true(b, e):
  match b:
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, e)
    case False{}:
      {==}

law or_false.left:
  for a: Bool
  for b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {a == False{} : Bool}

def or_false.left(a, b, e):
  match a:
    case True{}:
      e
    case False{}:
      {==}

law or_false.right:
  for a: Bool
  for b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {b == False{} : Bool}

def or_false.right(a, b, e):
  match a:
    case True{}:
      M1.eq.bit.absurd(&2, {b == False{} : Bool}, Equal.sym(Bool, True{},
        False{}, e))
    case False{}:
      e

law no_lf:
  for s: String
  for +e: {clean(s) == True{} : Bool}
  {String.contains(s, "\n") == False{} : Bool}

def no_lf(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +bad = Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 10))
      %Equal.sym(Bool, U32.is_eq(x, 10), False{}, or_false.right(
        U32.is_eq(x, 13), U32.is_eq(x, 10), not_true(bad,
          M1.eq.and.left(Bool.not(bad), clean(t), e)))) :
        {String.contains.if(t, "\n", String.contains.pre("", t, _)) == False{}
          : Bool}
      no_lf(t, M1.eq.and.right(Bool.not(bad), clean(t), e))

law no_cr:
  for s: String
  for +e: {clean(s) == True{} : Bool}
  {String.contains(s, "\r") == False{} : Bool}

def no_cr(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +bad = Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 10))
      %Equal.sym(Bool, U32.is_eq(x, 13), False{}, or_false.left(
        U32.is_eq(x, 13), U32.is_eq(x, 10), not_true(bad,
          M1.eq.and.left(Bool.not(bad), clean(t), e)))) :
        {String.contains.if(t, "\r", String.contains.pre("", t, _)) == False{}
          : Bool}
      no_cr(t, M1.eq.and.right(Bool.not(bad), clean(t), e))

law unfolded:
  for +s: String
  for +e: {clean(s) == True{} : Bool}
  {Http.field.folded(s) == False{} : Bool}

def unfolded(s, e):
  %Equal.sym(Bool, String.contains(s, "\n"), False{}, no_lf(s, e)) :
    {Bool.or(_, String.contains(s, "\r")) == False{} : Bool}
  no_cr(s, e)

# --- blanks ---

# a space or a tab is one String.trim drops
law blank_space.tab:
  for b: Bool
  for +x: U32
  for +eb: {U32.is_eq(x, 9) == b : Bool}
  for e: {b == True{} : Bool}
  {Char.is_space(Chr{x}) == True{} : Bool}

def blank_space.tab(b, x, eb, e):
  match b:
    case True{}:
      %Equal.sym(U32, x, 9, Eq.code_eq_true(x, 9, eb)) :
        {Char.is_space(Chr{_}) == True{} : Bool}
      {==}
    case False{}:
      M1.eq.bit.absurd(&2, {Char.is_space(Chr{x}) == True{} : Bool}, e)

law blank_space.at:
  for b: Bool
  for +x: U32
  for +eb: {U32.is_eq(x, 32) == b : Bool}
  for e: {Bool.or(b, U32.is_eq(x, 9)) == True{} : Bool}
  {Char.is_space(Chr{x}) == True{} : Bool}

def blank_space.at(b, x, eb, e):
  match b:
    case True{}:
      %Equal.sym(U32, x, 32, Eq.code_eq_true(x, 32, eb)) :
        {Char.is_space(Chr{_}) == True{} : Bool}
      {==}
    case False{}:
      blank_space.tab(U32.is_eq(x, 9), x, {==}, e)

law blank_space:
  for c: Char
  for e: {Http.blank(c) == True{} : Bool}
  {Char.is_space(c) == True{} : Bool}

def blank_space(c, e):
  match c:
    case Chr{+x}:
      blank_space.at(U32.is_eq(x, 32), x, {==}, e)

# and one that is not dropped is no blank
law unspaced_unblank:
  for b: Bool
  for +c: Char
  for +eb: {Http.blank(c) == b : Bool}
  for +e: {Char.is_space(c) == False{} : Bool}
  {b == False{} : Bool}

def unspaced_unblank(b, c, eb, e):
  match b:
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, Equal.trans(Bool,
        False{}, Char.is_space(c), True{},
        Equal.sym(Bool, Char.is_space(c), False{}, e), blank_space(c, eb)))
    case False{}:
      {==}

# the blanks before a text go, whichever trim takes them
law start_blanks:
  for p: String
  for +s: String
  for +ep: {blanks(p) == True{} : Bool}
  {String.trim_start(p ++ s) == String.trim_start(s) : String}

def start_blanks(p, s, ep):
  match p:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %Equal.sym(Bool, Char.is_space(h), True{}, blank_space(h,
        M1.eq.and.left(Http.blank(h), blanks(t), ep))) :
        {String.trim_start.if(t ++ s, h, _) == String.trim_start(s) : String}
      start_blanks(t, s, M1.eq.and.right(Http.blank(h), blanks(t), ep))

law skip_blanks:
  for p: String
  for +s: String
  for +ep: {blanks(p) == True{} : Bool}
  {Http.blanks.skip(p ++ s) == Http.blanks.skip(s) : String}

def skip_blanks(p, s, ep):
  match p:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %Equal.sym(Bool, Http.blank(h), True{},
        M1.eq.and.left(Http.blank(h), blanks(t), ep)) :
        {Http.blanks.skip.step(_, h, t ++ s, _u => Http.blanks.skip(t ++ s))
          == Http.blanks.skip(s) : String}
      skip_blanks(t, s, M1.eq.and.right(Http.blank(h), blanks(t), ep))

law blanks_more:
  for p: String
  for +c: Char
  for +ep: {blanks(p) == True{} : Bool}
  for +ec: {Http.blank(c) == True{} : Bool}
  {blanks(p ++ SCon{c, ""}) == True{} : Bool}

def blanks_more(p, c, ep, ec):
  match p:
    case SNil{}:
      and_both(Http.blank(c), True{}, ec, {==})
    case SCon{+h, +t}:
      and_both(Http.blank(h), blanks(t ++ SCon{c, ""}),
        M1.eq.and.left(Http.blank(h), blanks(t), ep),
        blanks_more(t, c, M1.eq.and.right(Http.blank(h), blanks(t), ep), ec))

# after the blanks a value ends with there is nothing String.trim drops, so
# its trim_start stops where the skip of blanks does
law start_skip.at:
  for b: Bool
  for +c: Char
  for +t: String
  for +eb: {Http.blank(c) == b : Bool}
  for e: {spaced(Http.blanks.skip.step(b, c, t, _u => Http.blanks.skip(t)))
    == False{} : Bool}
  for ih: @x: {spaced(Http.blanks.skip(t)) == False{} : Bool} ->
    {String.trim_start(t) == Http.blanks.skip(t) : String}
  {String.trim_start.if(t, c, Char.is_space(c))
    == Http.blanks.skip.step(b, c, t, _u => Http.blanks.skip(t)) : String}

def start_skip.at(b, c, t, eb, e, ih):
  match b:
    case True{}:
      %Equal.sym(Bool, Char.is_space(c), True{}, blank_space(c, eb)) :
        {String.trim_start.if(t, c, _) == Http.blanks.skip(t) : String}
      ih(e)
    case False{}:
      %Equal.sym(Bool, Char.is_space(c), False{}, e) :
        {String.trim_start.if(t, c, _) == SCon{c, t} : String}
      {==}

law start_skip:
  for s: String
  for +e: {spaced(Http.blanks.skip(s)) == False{} : Bool}
  {String.trim_start(s) == Http.blanks.skip(s) : String}

def start_skip(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      start_skip.at(Http.blank(c), c, t, {==}, e, x => start_skip(t, x))

# --- the halves of a pair ---

# the first of a pair
def pair.one(-A: Type, -B: Type, r: A & B) -> A:
  (a, _b) = r
  a

# and the second
def pair.two(-A: Type, -B: Type, r: A & B) -> B:
  (_a, b) = r
  b

# --- a field's line, once it is read ---

# a line that is a field: a name, a colon and a value both readings agree on
def Good(+l: String) -> Type:
  &h: Char -> &t: String -> &rw: String ->
    {l == SCon{h, t} ++ SCon{':', rw} : String} &
    {toks(SCon{h, t}) == True{} : Bool} &
    {String.trim(rw) == Http.field.value(rw) : String} &
    {Http.field.folded(Http.field.value(rw)) == False{} : Bool}

# every line so
def All(ls: List<&2, String>) -> Type:
  match ls:
    case []:
      Unit
    case h <> t:
      Good(h) & All(t)

# a field's name
def Named(+name: String) -> Data:
  +Sigma<{toks(name) == True{} : Bool},
    _ => {String.is_empty(name) == False{} : Bool}>

# what both trims make of a value's text after its colon
def Read(+rw: String, +v: String) -> Type:
  {String.trim(rw) == v : String} & {Http.field.value(rw) == v : String}

law good:
  for name: String
  for +rw: String
  for +v: String
  for named: Named(name)
  for read: Read(rw, v)
  for +folded: {Http.field.folded(v) == False{} : Bool}
  Good(name ++ SCon{':', rw})

def good(name, rw, v, named, read, folded):
  match name:
    case SNil{}:
      (tk, some) = named
      M1.eq.bit.absurd(&1, Good(SCon{':', rw}), Equal.sym(Bool, True{},
        False{}, some))
    case SCon{+h, +t}:
      (tk, some) = named
      (trimmed, +valued) = read
      (h, (t, (rw, ({==}, (tk, (Equal.trans(String, String.trim(rw), v,
        Http.field.value(rw), trimmed, Equal.sym(String, Http.field.value(rw),
          v, valued)),
        Equal.trans(Bool, Http.field.folded(Http.field.value(rw)),
          Http.field.folded(v), False{},
          Equal.cong(String, Bool, x => Http.field.folded(x),
            Http.field.value(rw), v, valued), folded)))))))

# the CR a line may end with
def end(cr: Bool) -> String:
  match cr:
    case True{}:
      "\r"
    case False{}:
      ""

law empty_value:
  for +lead: String
  for +cr: Bool
  for +e: {blanks(lead) == True{} : Bool}
  Read(lead ++ end(cr), "")

def empty_value(lead, cr, e):
  match cr:
    case True{}:
      (Equal.cong(String, String, x => String.trim_end(x),
          String.trim_start(lead ++ "\r"), "", start_blanks(lead, "\r", e)),
        Equal.cong(String, String,
          x => String.reverse(Http.blanks.skip(Http.line.end(
            String.reverse(x)))),
          Http.blanks.skip(lead ++ "\r"), "\r", skip_blanks(lead, "\r", e)))
    case False{}:
      (Equal.cong(String, String, x => String.trim_end(x),
          String.trim_start(lead ++ ""), "", start_blanks(lead, "", e)),
        Equal.cong(String, String,
          x => String.reverse(Http.blanks.skip(Http.line.end(
            String.reverse(x)))),
          Http.blanks.skip(lead ++ ""), "", skip_blanks(lead, "", e)))

# the line's end taken off a value read back to front
law line_end:
  for +cr: Bool
  for +cur: String
  for +e: {clean(cur) == True{} : Bool}
  {Http.line.end(end(cr) ++ cur) == cur : String}

def line_end(cr, cur, e):
  match cr:
    case True{}:
      {==}
    case False{}:
      match cur:
        case SNil{}:
          {==}
        case SCon{Chr{+x}, +t}:
          +bad = Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 10))
          Equal.cong(Bool, String, b => Http.line.end.step(b, Chr{x}, t),
            U32.is_eq(x, 13), False{}, or_false.left(U32.is_eq(x, 13),
              U32.is_eq(x, 10), not_true(bad,
                M1.eq.and.left(Bool.not(bad), clean(t), e))))

law start_end:
  for +cr: Bool
  for +cur: String
  {String.trim_start(end(cr) ++ cur) == String.trim_start(cur) : String}

def start_end(cr, cur):
  match cr:
    case True{}:
      {==}
    case False{}:
      {==}

law rev_same:
  for +cr: Bool
  {String.reverse(end(cr)) == end(cr) : String}

def rev_same(cr):
  match cr:
    case True{}:
      {==}
    case False{}:
      {==}

law rev_end:
  for +cr: Bool
  for +x: String
  {String.reverse(x ++ end(cr)) == end(cr) ++ String.reverse(x) : String}

def rev_end(cr, x):
  Equal.trans(String, String.reverse(x ++ end(cr)),
    String.reverse(end(cr)) ++ String.reverse(x),
    end(cr) ++ String.reverse(x), Trim.rev_tail(x, end(cr)),
    Equal.cong(String, String, z => z ++ String.reverse(x),
      String.reverse(end(cr)), end(cr), rev_same(cr)))

# a value that has characters: its first is nothing String.trim drops, and so
# is its last once the blanks after it are left out
law full_value:
  for +lead: String
  for +cr: Bool
  for +cur: String
  for +d: Char
  for +v: String
  for +el: {blanks(lead) == True{} : Bool}
  for +ec: {clean(cur) == True{} : Bool}
  for +er: {String.reverse(cur) == SCon{d, v} : String}
  for +ed: {Char.is_space(d) == False{} : Bool}
  for +es: {spaced(Http.blanks.skip(cur)) == False{} : Bool}
  Read(lead ++ (String.reverse(cur) ++ end(cr)),
    String.reverse(Http.blanks.skip(cur)))

def full_value(lead, cr, cur, d, v, el, ec, er, ed, es):
  +x = SCon{d, v} ++ end(cr)
  +rw = lead ++ (String.reverse(cur) ++ end(cr))
  +out = String.reverse(Http.blanks.skip(cur))
  +eback = Equal.trans(String, String.reverse(SCon{d, v}),
    String.reverse(String.reverse(cur)), cur,
    Equal.cong(String, String, z => String.reverse(z), SCon{d, v},
      String.reverse(cur), Equal.sym(String, String.reverse(cur), SCon{d, v},
        er)), rev_rev(cur))
  +erx = Equal.trans(String, String.reverse(x),
    end(cr) ++ String.reverse(SCon{d, v}), end(cr) ++ cur,
    rev_end(cr, SCon{d, v}), Equal.cong(String, String, z => end(cr) ++ z,
      String.reverse(SCon{d, v}), cur, eback))
  +erw = Equal.cong(String, String, z => lead ++ (z ++ end(cr)),
    String.reverse(cur), SCon{d, v}, er)
  +estart = Equal.trans(String, String.trim_start(rw),
    String.trim_start(lead ++ x), x,
    Equal.cong(String, String, z => String.trim_start(z), rw, lead ++ x, erw),
    Equal.trans(String, String.trim_start(lead ++ x), String.trim_start(x), x,
      start_blanks(lead, x, el),
      Equal.cong(Bool, String,
        b => String.trim_start.if(v ++ end(cr), d, b), Char.is_space(d),
        False{}, ed)))
  +eskip = Equal.trans(String, Http.blanks.skip(rw),
    Http.blanks.skip(lead ++ x), x,
    Equal.cong(String, String, z => Http.blanks.skip(z), rw, lead ++ x, erw),
    Equal.trans(String, Http.blanks.skip(lead ++ x), Http.blanks.skip(x), x,
      skip_blanks(lead, x, el),
      Equal.cong(Bool, String,
        b => Http.blanks.skip.step(b, d, v ++ end(cr),
          _u => Http.blanks.skip(v ++ end(cr))), Http.blank(d), False{},
        unspaced_unblank(Http.blank(d), d, {==}, ed))))
  +trimmed = Equal.trans(String, String.trim(rw), String.trim_end(x), out,
    Equal.cong(String, String, z => String.trim_end(z), String.trim_start(rw),
      x, estart),
    Equal.cong(String, String, z => String.reverse(z),
      String.trim_start(String.reverse(x)), Http.blanks.skip(cur),
      Equal.trans(String, String.trim_start(String.reverse(x)),
        String.trim_start(end(cr) ++ cur), Http.blanks.skip(cur),
        Equal.cong(String, String, z => String.trim_start(z),
          String.reverse(x), end(cr) ++ cur, erx),
        Equal.trans(String, String.trim_start(end(cr) ++ cur),
          String.trim_start(cur), Http.blanks.skip(cur), start_end(cr, cur),
          start_skip(cur, es)))))
  +valued = Equal.trans(String, Http.field.value(rw),
    String.reverse(Http.blanks.skip(Http.line.end(String.reverse(x)))), out,
    Equal.cong(String, String,
      z => String.reverse(Http.blanks.skip(Http.line.end(String.reverse(z)))),
      Http.blanks.skip(rw), x, eskip),
    Equal.cong(String, String,
      z => String.reverse(Http.blanks.skip(z)),
      Http.line.end(String.reverse(x)), cur,
      Equal.trans(String, Http.line.end(String.reverse(x)),
        Http.line.end(end(cr) ++ cur), cur,
        Equal.cong(String, String, z => Http.line.end(z), String.reverse(x),
          end(cr) ++ cur, erx), line_end(cr, cur, ec))))
  (trimmed, valued)

# --- a name's colon ---

# a falsehood gives anything
law lost:
  for -P: Data
  for e: {True{} == False{} : Bool}
  P

def lost(P, e):
  M1.eq.bit.absurd(&2, P, Equal.sym(Bool, True{}, False{}, e))

# what a name may hold is a token's character, which in lower case is no colon
law holds.of:
  for b: Bool
  for +c: U32
  for +e: {Scan.name.lower(b, c) == True{} : Bool}
  {b == True{} : Bool}

def holds.of(b, c, e):
  match b:
    case True{}:
      {==}
    case False{}:
      e

law holds.tok:
  for +c: U32
  for +e: {Scan.name.holds(c) == True{} : Bool}
  {Safe.tchar.quick(c) == True{} : Bool}

def holds.tok(c, e):
  holds.of(Safe.tchar.quick(c), c, e)

law holds.low:
  for b: Bool
  for +c: U32
  for +e: {Scan.name.lower(b, c) == True{} : Bool}
  {Char.is_eq(Char.to_lower(Chr{c}), ':') == False{} : Bool}

def holds.low(b, c, e):
  match b:
    case True{}:
      not_true(Char.is_eq(Char.to_lower(Chr{c}), ':'), e)
    case False{}:
      lost({Char.is_eq(Char.to_lower(Chr{c}), ':') == False{} : Bool},
        Equal.sym(Bool, False{}, True{}, e))

# a token's character is no colon, LF or NUL
law token_not:
  for b: Bool
  for +x: U32
  for +y: U32
  for +eb: {U32.is_eq(x, y) == b : Bool}
  for +no: {Safe.tchar.quick(y) == False{} : Bool}
  for +yes: {Safe.tchar.quick(x) == True{} : Bool}
  {b == False{} : Bool}

def token_not(b, x, y, eb, no, yes):
  match b:
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, Equal.trans(Bool,
        False{}, Safe.tchar.quick(x), True{},
        Equal.sym(Bool, Safe.tchar.quick(x), False{}, Equal.trans(Bool,
          Safe.tchar.quick(x), Safe.tchar.quick(y), False{},
          Equal.cong(U32, Bool, z => Safe.tchar.quick(z), x, y,
            Eq.code_eq_true(x, y, eb)), no)), yes))
    case False{}:
      {==}

law cut_hit:
  for rw: String
  for +c: Char
  {Http.colon.go(rw, c, True{}) == Http.Cut{"", rw} : Http.Cut}

def cut_hit(rw, c):
  match rw:
    case SNil{}:
      {==}
    case SCon{Chr{_}, _}:
      {==}

# the walk to a colon, past a token's characters
law cut_go:
  for s: String
  for +c: Char
  for +rw: String
  for +e: {toks(s) == True{} : Bool}
  {Http.colon.go(s ++ SCon{':', rw}, c, False{}) == Http.Cut{SCon{c, s}, rw}
    : Http.Cut}

def cut_go(s, c, rw, e):
  match s:
    case SNil{}:
      %Equal.sym(Http.Cut, Http.colon.go(rw, ':', True{}), Http.Cut{"", rw},
        cut_hit(rw, ':')) :
        {Http.divide.push(c, _) == Http.Cut{SCon{c, ""}, rw} : Http.Cut}
      {==}
    case SCon{Chr{+d}, +t}:
      +ed = token_not(U32.is_eq(d, 58), d, 58, {==}, {==},
        holds.tok(d, M1.eq.and.left(Scan.name.holds(d), toks(t), e)))
      %Equal.sym(Bool, U32.is_eq(d, 58), False{}, ed) :
        {Http.divide.push(c, Http.colon.go(t ++ SCon{':', rw}, Chr{d}, _))
          == Http.Cut{SCon{c, SCon{Chr{d}, t}}, rw} : Http.Cut}
      %Equal.sym(Http.Cut, Http.colon.go(t ++ SCon{':', rw}, Chr{d}, False{}),
        Http.Cut{SCon{Chr{d}, t}, rw}, cut_go(t, Chr{d}, rw,
          M1.eq.and.right(Scan.name.holds(d), toks(t), e))) :
        {Http.divide.push(c, _) == Http.Cut{SCon{c, SCon{Chr{d}, t}}, rw}
          : Http.Cut}
      {==}

law cut_named:
  for name: String
  for +rw: String
  for named: Named(name)
  {Http.colon.cut(name ++ SCon{':', rw}) == Http.Cut{name, rw} : Http.Cut}

def cut_named(name, rw, named):
  match name:
    case SNil{}:
      (tk, some) = named
      M1.eq.bit.absurd(&2, {Http.colon.cut(SCon{':', rw}) == Http.Cut{"", rw}
        : Http.Cut}, Equal.sym(Bool, True{}, False{}, some))
    case SCon{Chr{+x}, +t}:
      (+tk, some) = named
      +ex = token_not(U32.is_eq(x, 58), x, 58, {==}, {==},
        holds.tok(x, M1.eq.and.left(Scan.name.holds(x), toks(t), tk)))
      %Equal.sym(Bool, U32.is_eq(x, 58), False{}, ex) :
        {Http.colon.go(t ++ SCon{':', rw}, Chr{x}, _)
          == Http.Cut{SCon{Chr{x}, t}, rw} : Http.Cut}
      cut_go(t, Chr{x}, rw,
        M1.eq.and.right(Scan.name.holds(x), toks(t), tk))

# --- the fields in order ---

law go_fields:
  for xs: List<&2, Http.Header>
  for +ys: List<&2, Http.Header>
  for +zs: List<&2, Http.Header>
  {List.append(&2, Http.Header, List.reverse.go(&2, Http.Header, xs, ys), zs)
    == List.reverse.go(&2, Http.Header, xs,
      List.append(&2, Http.Header, ys, zs)) : List<&2, Http.Header>}

def go_fields(xs, ys, zs):
  match xs:
    case []:
      {==}
    case +h <> t:
      go_fields(t, h <> ys, zs)

law last_field:
  for +h: Http.Header
  for +acc: List<&2, Http.Header>
  for +more: List<&2, Http.Header>
  {List.append(&2, Http.Header,
      List.reverse(&2, Http.Header, h <> acc), more)
    == List.append(&2, Http.Header, List.reverse(&2, Http.Header, acc),
      h <> more) : List<&2, Http.Header>}

def last_field(h, acc, more):
  Equal.trans(List<&2, Http.Header>,
    List.append(&2, Http.Header, List.reverse(&2, Http.Header, h <> acc),
      more),
    List.reverse.go(&2, Http.Header, acc, h <> more),
    List.append(&2, Http.Header, List.reverse(&2, Http.Header, acc),
      h <> more),
    go_fields(acc, [h], more),
    Equal.sym(List<&2, Http.Header>,
      List.append(&2, Http.Header, List.reverse(&2, Http.Header, acc),
        h <> more),
      List.reverse.go(&2, Http.Header, acc, h <> more),
      go_fields(acc, [], h <> more)))

# --- the lines a pass reads ---

# a text before the first of some lines
def glue(pre: String, ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case []:
      [pre]
    case h <> t:
      (pre ++ h) <> t

law glue_push:
  for +pre: String
  for +c: Char
  for ls: List<&2, String>
  {glue(pre, String.split.push(c, ls)) == glue(pre ++ SCon{c, ""}, ls)
    : List<&2, String>}

def glue_push(pre, c, ls):
  match ls:
    case []:
      {==}
    case +h <> +t:
      Equal.cong(String, List<&2, String>, x => x <> t, pre ++ SCon{c, h},
        (pre ++ SCon{c, ""}) ++ h,
        Equal.sym(String, (pre ++ SCon{c, ""}) ++ h, pre ++ SCon{c, h},
          assoc(pre, SCon{c, ""}, h)))

# a character that ends no line goes on the one in hand
law shift:
  for +pre: String
  for +x: U32
  for +t: String
  for +e: {U32.is_eq(x, 10) == False{} : Bool}
  {glue(pre, String.lines(SCon{Chr{x}, t}))
    == glue(pre ++ SCon{Chr{x}, ""}, String.lines(t)) : List<&2, String>}

def shift(pre, x, t, e):
  %Equal.sym(Bool, U32.is_eq(x, 10), False{}, e) :
    {glue(pre, String.split.fin(Chr{x}, String.split(t, '\n'), _))
      == glue(pre ++ SCon{Chr{x}, ""}, String.lines(t)) : List<&2, String>}
  glue_push(pre, Chr{x}, String.split(t, '\n'))

law glue_none:
  for ls: List<&2, String>
  for e: {Trim.some(ls) == True{} : Bool}
  {glue("", ls) == ls : List<&2, String>}

def glue_none(ls, e):
  match ls:
    case []:
      M1.eq.bit.absurd(&2, {[""] == [] : List<&2, String>}, e)
    case _h <> _t:
      {==}

# what is said of a head's fields, given the lines after its first
def Rest(
  p: Scan.Parsed,
  first: String,
  acc: List<&2, Http.Header>,
  +ls: List<&2, String>
) -> Type:
  {p == Scan.Parsed{first, List.append(&2, Http.Header,
    List.reverse(&2, Http.Header, acc), Http.head.list(ls))} : Scan.Parsed}
  & All(ls)

# the lines of a text that starts by ending the line in hand
def Broken(
  p: Scan.Parsed,
  first: String,
  acc: List<&2, Http.Header>,
  +ls: List<&2, String>
) -> Type:
  &rest: List<&2, String> ->
    {ls == "" <> rest : List<&2, String>} & Rest(p, first, acc, rest)

# a head's lines: the first the one read, the others the fields read
def Found(p: Scan.Parsed, +ls: List<&2, String>) -> Type:
  &rest: List<&2, String> -> &first: String ->
    {ls == first <> rest : List<&2, String>} & Rest(p, first, [], rest)

# what a pass that reads a head says of the lines left, from where it stands
def Claim(at: Scan.At, p: Scan.Parsed, +ls: List<&2, String>) -> Type:
  match at:
    case Scan.First{cur}:
      &rest: List<&2, String> -> &first: String ->
        {glue(String.reverse(cur), ls) == first <> rest : List<&2, String>} &
        Rest(p, first, [], rest)
    case Scan.FirstLf{cur}:
      &rest: List<&2, String> ->
        {ls == "" <> rest : List<&2, String>} &
        Rest(p, String.reverse(SCon{'\r', cur}), [], rest)
    case Scan.Name{first, acc, cur}:
      Rest(p, first, acc, glue(String.reverse(cur), ls))
    case Scan.Colon{first, acc, name}:
      @lead: String -> @e: {blanks(lead) == True{} : Bool} ->
        Rest(p, first, acc, glue(name ++ SCon{':', lead}, ls))
    case Scan.Value{first, acc, name, cur}:
      @lead: String -> @e: {blanks(lead) == True{} : Bool} ->
        Rest(p, first, acc,
          glue(name ++ SCon{':', lead ++ String.reverse(cur)}, ls))
    case Scan.Lf{first, acc}:
      &rest: List<&2, String> ->
        {ls == "" <> rest : List<&2, String>} & Rest(p, first, acc, rest)
    case Scan.Dead{}:
      Unit

# what is known of a value that has characters
def Full(+cur: String) -> Data:
  +Sigma<{clean(cur) == True{} : Bool}, _ =>
    +Sigma<Char, d => +Sigma<String, v =>
      +Sigma<{String.reverse(cur) == SCon{d, v} : String},
        _ => {Char.is_space(d) == False{} : Bool}>>>>

# what holds of where a pass stands
def Inv(at: Scan.At) -> Type:
  match at:
    case Scan.First{_cur}:
      Unit
    case Scan.FirstLf{_cur}:
      Unit
    case Scan.Name{_first, _acc, cur}:
      {toks(cur) == True{} : Bool}
    case Scan.Colon{_first, _acc, name}:
      Named(name)
    case Scan.Value{_first, _acc, name, cur}:
      Named(name) & Full(cur)
    case Scan.Lf{_first, _acc}:
      Unit
    case Scan.Dead{}:
      Unit

# --- a pass that gives up reads nothing ---

def some(m: Maybe<&2, Scan.Parsed>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_p}:
      True{}

law none_some:
  for -P: Type
  for -p: Scan.Parsed
  for -m: Maybe<&2, Scan.Parsed>
  for e: {Some{p} == m : Maybe<&2, Scan.Parsed>}
  for h: {some(m) == False{} : Bool}
  P

def none_some(P, p, m, e, h):
  M1.eq.bit.absurd(&1, P, Equal.sym(Bool, True{}, False{}, Equal.trans(Bool,
    True{}, some(m), False{},
    Equal.cong(Maybe<&2, Scan.Parsed>, Bool, x => some(x), Some{p}, m, e), h)))

law dead:
  for s: String
  {some(Scan.finish(Scan.walk(s, Scan.Dead{}))) == False{} : Bool}

def dead(s):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{_}, t}:
      dead(t)

law gone:
  for -P: Type
  for -p: Scan.Parsed
  for +t: String
  for e: {Some{p} == Scan.finish(Scan.walk(t, Scan.Dead{}))
    : Maybe<&2, Scan.Parsed>}
  P

def gone(P, p, t, e):
  none_some(P, p, Scan.finish(Scan.walk(t, Scan.Dead{})), e, dead(t))

# --- a field's line, its end reached ---

# the fields after one whose value the pass took
law took:
  for back: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +more: List<&2, Http.Header>
  for e: {Some{more} == Scan.field.kept(acc, name, back)
    : Maybe<&2, List<&2, Http.Header>>}
  {more == Http.H{name, String.reverse(back)} <> acc : List<&2, Http.Header>}
  & {spaced(back) == False{} : Bool}

def fields.of(m: Maybe<&2, List<&2, Http.Header>>) -> List<&2, Http.Header>:
  match m:
    case None{}:
      []
    case Some{x}:
      x

def fields.had(m: Maybe<&2, List<&2, Http.Header>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_x}:
      True{}

law took_done:
  for b: Bool
  for +c: Char
  for +t: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +more: List<&2, Http.Header>
  for +eb: {Char.is_space(c) == b : Bool}
  for e: {Some{more} == Scan.field.done(b, acc, name, SCon{c, t})
    : Maybe<&2, List<&2, Http.Header>>}
  {more == Http.H{name, String.reverse(SCon{c, t})} <> acc
    : List<&2, Http.Header>}
  & {Char.is_space(c) == False{} : Bool}

def took_done(b, c, t, acc, name, more, eb, e):
  match b:
    case True{}:
      M1.eq.bit.absurd(&1,
        {more == Http.H{name, String.reverse(SCon{c, t})} <> acc
          : List<&2, Http.Header>} & {Char.is_space(c) == False{} : Bool},
        Equal.sym(Bool, True{}, False{},
          Equal.cong(Maybe<&2, List<&2, Http.Header>>, Bool,
            x => fields.had(x), Some{more}, None{}, e)))
    case False{}:
      (Equal.cong(Maybe<&2, List<&2, Http.Header>>, List<&2, Http.Header>,
          x => fields.of(x), Some{more},
          Some{Http.H{name, String.reverse(SCon{c, t})} <> acc}, e), eb)

def took(back, acc, name, more, e):
  match back:
    case SNil{}:
      (Equal.cong(Maybe<&2, List<&2, Http.Header>>, List<&2, Http.Header>,
          x => fields.of(x), Some{more}, Some{Http.H{name, ""} <> acc}, e),
        {==})
    case SCon{Chr{+c}, +t}:
      took_done(Char.is_space(Chr{c}), Chr{c}, t, acc, name, more, {==}, e)

# the lines from a field's on, its line's end read
law closed:
  for +p: Scan.Parsed
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +rw: String
  for +v: String
  for +line: String
  for +rest: List<&2, String>
  for +el: {line == name ++ SCon{':', rw} : String}
  for named: Named(name)
  for read: Read(rw, v)
  for +folded: {Http.field.folded(v) == False{} : Bool}
  for r: Rest(p, first, Http.H{name, v} <> acc, rest)
  Rest(p, first, acc, line <> rest)

def closed(p, first, acc, name, rw, v, line, rest, el, named, read, folded, r):
  (+tk, +some) = named
  (+trimmed, +valued) = read
  (+ep, all) = r
  +eline = Equal.trans(Maybe<&2, Http.Header>, Http.head.line(line),
    Http.head.from_cut(Http.colon.cut(name ++ SCon{':', rw})),
    Some{Http.H{name, v}},
    Equal.cong(String, Maybe<&2, Http.Header>, x => Http.head.line(x), line,
      name ++ SCon{':', rw}, el),
    Equal.trans(Maybe<&2, Http.Header>,
      Http.head.from_cut(Http.colon.cut(name ++ SCon{':', rw})),
      Http.head.from_kept(name, rw), Some{Http.H{name, v}},
      Equal.cong(Http.Cut, Maybe<&2, Http.Header>,
        x => Http.head.from_cut(x), Http.colon.cut(name ++ SCon{':', rw}),
        Http.Cut{name, rw}, cut_named(name, rw, (tk, some))),
      Equal.trans(Maybe<&2, Http.Header>, Http.head.from_kept(name, rw),
        Http.field.keep(name, v, Http.field.folded(v)), Some{Http.H{name, v}},
        Equal.cong(String, Maybe<&2, Http.Header>,
          x => Http.field.keep(name, x, Http.field.folded(x)),
          String.trim(rw), v, trimmed),
        Equal.cong(Bool, Maybe<&2, Http.Header>,
          b => Http.field.keep(name, v, b), Http.field.folded(v), False{},
          folded))))
  +eg = Equal.sym(String, line, name ++ SCon{':', rw}, el)
  (Equal.trans(Scan.Parsed, p,
      Scan.Parsed{first, List.append(&2, Http.Header,
        List.reverse(&2, Http.Header, Http.H{name, v} <> acc),
        Http.head.list(rest))},
      Scan.Parsed{first, List.append(&2, Http.Header,
        List.reverse(&2, Http.Header, acc), Http.head.list(line <> rest))},
      ep,
      Equal.cong(List<&2, Http.Header>, Scan.Parsed,
        x => Scan.Parsed{first, x},
        List.append(&2, Http.Header,
          List.reverse(&2, Http.Header, Http.H{name, v} <> acc),
          Http.head.list(rest)),
        List.append(&2, Http.Header, List.reverse(&2, Http.Header, acc),
          Http.head.list(line <> rest)),
        Equal.trans(List<&2, Http.Header>,
          List.append(&2, Http.Header,
            List.reverse(&2, Http.Header, Http.H{name, v} <> acc),
            Http.head.list(rest)),
          List.append(&2, Http.Header, List.reverse(&2, Http.Header, acc),
            Http.H{name, v} <> Http.head.list(rest)),
          List.append(&2, Http.Header, List.reverse(&2, Http.Header, acc),
            Http.head.list(line <> rest)),
          last_field(Http.H{name, v}, acc, Http.head.list(rest)),
          Equal.cong(Maybe<&2, Http.Header>, List<&2, Http.Header>,
            x => List.append(&2, Http.Header,
              List.reverse(&2, Http.Header, acc),
              Http.head.cons(x, Http.head.list(rest))),
            Some{Http.H{name, v}}, Http.head.line(line),
            Equal.sym(Maybe<&2, Http.Header>, Http.head.line(line),
              Some{Http.H{name, v}}, eline))))),
    (%eg : Good(_)
      good(name, rw, v, (tk, some), (trimmed, valued), folded), all))

# --- the head's end ---

# a field's value ended by the head's end, or by a CR
law empty_read:
  for +lead: String
  for +cr: Bool
  for +e: {blanks(lead) == True{} : Bool}
  Read(lead ++ end(cr), "")

def empty_read(lead, cr, e):
  match cr:
    case True{}:
      (Equal.cong(String, String, x => String.trim_end(x),
          String.trim_start(lead ++ "\r"), "", start_blanks(lead, "\r", e)),
        Equal.cong(String, String,
          x => String.reverse(Http.blanks.skip(Http.line.end(
            String.reverse(x)))),
          Http.blanks.skip(lead ++ "\r"), "\r", skip_blanks(lead, "\r", e)))
    case False{}:
      (Equal.cong(String, String, x => String.trim_end(x),
          String.trim_start(lead ++ ""), "", start_blanks(lead, "", e)),
        Equal.cong(String, String,
          x => String.reverse(Http.blanks.skip(Http.line.end(
            String.reverse(x)))),
          Http.blanks.skip(lead ++ ""), "", skip_blanks(lead, "", e)))

law none_after:
  for xs: List<&2, Http.Header>
  {List.append(&2, Http.Header, xs, []) == xs : List<&2, Http.Header>}

def none_after(xs):
  match xs:
    case []:
      {==}
    case +h <> +t:
      Equal.cong(List<&2, Http.Header>, List<&2, Http.Header>, x => h <> x,
        List.append(&2, Http.Header, t, []), t, none_after(t))

# the last line, ended by the head's end
law last:
  for +p: Scan.Parsed
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +rw: String
  for +v: String
  for +line: String
  for +el: {line == name ++ SCon{':', rw} : String}
  for named: Named(name)
  for read: Read(rw, v)
  for +folded: {Http.field.folded(v) == False{} : Bool}
  for +ep: {p == Scan.Parsed{first,
    List.reverse(&2, Http.Header, Http.H{name, v} <> acc)} : Scan.Parsed}
  Rest(p, first, acc, [line])

def last(p, first, acc, name, rw, v, line, el, named, read, folded, ep):
  closed(p, first, acc, name, rw, v, line, [], el, named, read, folded,
    (Equal.trans(Scan.Parsed, p,
      Scan.Parsed{first,
        List.reverse(&2, Http.Header, Http.H{name, v} <> acc)},
      Scan.Parsed{first, List.append(&2, Http.Header,
        List.reverse(&2, Http.Header, Http.H{name, v} <> acc), [])},
      ep,
      Equal.cong(List<&2, Http.Header>, Scan.Parsed,
        x => Scan.Parsed{first, x},
        List.reverse(&2, Http.Header, Http.H{name, v} <> acc),
        List.append(&2, Http.Header,
          List.reverse(&2, Http.Header, Http.H{name, v} <> acc), []),
        Equal.sym(List<&2, Http.Header>,
          List.append(&2, Http.Header,
            List.reverse(&2, Http.Header, Http.H{name, v} <> acc), []),
          List.reverse(&2, Http.Header, Http.H{name, v} <> acc),
          none_after(List.reverse(&2, Http.Header, Http.H{name, v} <> acc))))),
      Unit{}))


# --- the pass's steps ---

# a CR is no LF
law cr_no_lf:
  for b: Bool
  for +x: U32
  for +eb: {U32.is_eq(x, 10) == b : Bool}
  for +e: {U32.is_eq(x, 13) == True{} : Bool}
  {b == False{} : Bool}

def cr_no_lf(b, x, eb, e):
  match b:
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, Equal.trans(Bool,
        False{}, U32.is_eq(x, 10), True{},
        Equal.sym(Bool, U32.is_eq(x, 10), False{}, Equal.trans(Bool,
          U32.is_eq(x, 10), U32.is_eq(13, 10), False{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, 10), x, 13,
            Eq.code_eq_true(x, 13, e)), {==})), eb))
    case False{}:
      {==}

# nor is a space or a tab
law blank_no_lf.at:
  for b: Bool
  for +x: U32
  for +eb: {U32.is_eq(x, 32) == b : Bool}
  for +e: {Bool.or(b, U32.is_eq(x, 9)) == True{} : Bool}
  for +lf: {U32.is_eq(x, 10) == True{} : Bool}
  {True{} == False{} : Bool}

def blank_no_lf.at(b, x, eb, e, lf):
  match b:
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, Equal.trans(Bool,
        False{}, U32.is_eq(x, 32), True{},
        Equal.sym(Bool, U32.is_eq(x, 32), False{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, 32), x, 10,
            Eq.code_eq_true(x, 10, lf))), eb))
    case False{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, Equal.trans(Bool,
        False{}, U32.is_eq(x, 9), True{},
        Equal.sym(Bool, U32.is_eq(x, 9), False{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, 9), x, 10,
            Eq.code_eq_true(x, 10, lf))), e))

law blank_no_lf:
  for b: Bool
  for +x: U32
  for +eb: {U32.is_eq(x, 10) == b : Bool}
  for +e: {Bool.or(U32.is_eq(x, 32), U32.is_eq(x, 9)) == True{} : Bool}
  {b == False{} : Bool}

def blank_no_lf(b, x, eb, e):
  match b:
    case True{}:
      blank_no_lf.at(U32.is_eq(x, 32), x, {==}, e, eb)
    case False{}:
      {==}

# the pass that has read one more character of the line in hand
law on_line:
  for +p: Scan.Parsed
  for +first: String
  for +acc: List<&2, Http.Header>
  for +pre: String
  for +more: String
  for +x: U32
  for +t: String
  for +e10: {U32.is_eq(x, 10) == False{} : Bool}
  for +em: {pre ++ SCon{Chr{x}, ""} == more : String}
  for r: Rest(p, first, acc, glue(more, String.lines(t)))
  Rest(p, first, acc, glue(pre, String.lines(SCon{Chr{x}, t})))

def on_line(p, first, acc, pre, more, x, t, e10, em, r):
  %Equal.sym(List<&2, String>, glue(pre, String.lines(SCon{Chr{x}, t})),
    glue(more, String.lines(t)), Equal.trans(List<&2, String>,
      glue(pre, String.lines(SCon{Chr{x}, t})),
      glue(pre ++ SCon{Chr{x}, ""}, String.lines(t)),
      glue(more, String.lines(t)), shift(pre, x, t, e10),
      Equal.cong(String, List<&2, String>, z => glue(z, String.lines(t)),
        pre ++ SCon{Chr{x}, ""}, more, em))) : Rest(p, first, acc, _)
  r

# the lines of a text whose first character is a CR, its line ending there
law cr_line:
  for +pre: String
  for +x: U32
  for +t: String
  for +rest: List<&2, String>
  for +e13: {U32.is_eq(x, 13) == True{} : Bool}
  for +el: {String.lines(t) == "" <> rest : List<&2, String>}
  {glue(pre, String.lines(SCon{Chr{x}, t})) == (pre ++ "\r") <> rest
    : List<&2, String>}

def cr_line(pre, x, t, rest, e13, el):
  +e10 = cr_no_lf(U32.is_eq(x, 10), x, {==}, e13)
  Equal.trans(List<&2, String>,
    glue(pre, String.lines(SCon{Chr{x}, t})),
    glue(pre ++ SCon{Chr{x}, ""}, String.lines(t)),
    (pre ++ "\r") <> rest, shift(pre, x, t, e10),
    Equal.trans(List<&2, String>,
      glue(pre ++ SCon{Chr{x}, ""}, String.lines(t)),
      glue(pre ++ "\r", "" <> rest), (pre ++ "\r") <> rest,
      Equal.trans(List<&2, String>,
        glue(pre ++ SCon{Chr{x}, ""}, String.lines(t)),
        glue(pre ++ SCon{Chr{x}, ""}, "" <> rest),
        glue(pre ++ "\r", "" <> rest),
        Equal.cong(List<&2, String>, List<&2, String>,
          z => glue(pre ++ SCon{Chr{x}, ""}, z), String.lines(t), "" <> rest,
          el),
        Equal.cong(U32, List<&2, String>,
          z => glue(pre ++ SCon{Chr{z}, ""}, "" <> rest), x, 13,
          Eq.code_eq_true(x, 13, e13))),
      Equal.cong(String, List<&2, String>, z => z <> rest,
        (pre ++ "\r") ++ "", pre ++ "\r", Trim.app_nil(pre ++ "\r"))))

# a field's line that ends in a CR, the lines after its LF read
law cr_field:
  for +p: Scan.Parsed
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +rw: String
  for +v: String
  for +pre: String
  for +x: U32
  for +t: String
  for +rest: List<&2, String>
  for +e13: {U32.is_eq(x, 13) == True{} : Bool}
  for +el: {String.lines(t) == "" <> rest : List<&2, String>}
  for +eline: {pre ++ "\r" == name ++ SCon{':', rw} : String}
  for named: Named(name)
  for read: Read(rw, v)
  for +folded: {Http.field.folded(v) == False{} : Bool}
  for r: Rest(p, first, Http.H{name, v} <> acc, rest)
  Rest(p, first, acc, glue(pre, String.lines(SCon{Chr{x}, t})))

def cr_field(
  p,
  first,
  acc,
  name,
  rw,
  v,
  pre,
  x,
  t,
  rest,
  e13,
  el,
  eline,
  named,
  read,
  folded,
  r
):
  %Equal.sym(List<&2, String>, glue(pre, String.lines(SCon{Chr{x}, t})),
    (pre ++ "\r") <> rest, cr_line(pre, x, t, rest, e13, el)) :
    Rest(p, first, acc, _)
  closed(p, first, acc, name, rw, v, pre ++ "\r", rest, eline, named, read,
    folded, r)

# name, colon, lead and more, however they are joined
law line_text:
  for +name: String
  for +lead: String
  for +x: String
  for +y: String
  {(name ++ SCon{':', lead ++ x}) ++ y == name ++ SCon{':', lead ++ (x ++ y)}
    : String}

def line_text(name, lead, x, y):
  Equal.trans(String, (name ++ SCon{':', lead ++ x}) ++ y,
    name ++ SCon{':', (lead ++ x) ++ y},
    name ++ SCon{':', lead ++ (x ++ y)},
    assoc(name, SCon{':', lead ++ x}, y),
    Equal.cong(String, String, z => name ++ SCon{':', z}, (lead ++ x) ++ y,
      lead ++ (x ++ y), assoc(lead, x, y)))

# what a value's text is read as, and that it is not folded
law value_read:
  for +lead: String
  for +cr: Bool
  for +cur: String
  for +el: {blanks(lead) == True{} : Bool}
  for full: Full(cur)
  for +es: {spaced(Http.blanks.skip(cur)) == False{} : Bool}
  Read(lead ++ (String.reverse(cur) ++ end(cr)),
    String.reverse(Http.blanks.skip(cur)))
  & {Http.field.folded(String.reverse(Http.blanks.skip(cur))) == False{} : Bool}

def value_read(lead, cr, cur, el, full, es):
  (+ec, shape) = full
  (+d, shape2) = shape
  (+v, both) = shape2
  (+er, +ed) = both
  +out = String.reverse(Http.blanks.skip(cur))
  (full_value(lead, cr, cur, d, v, el, ec, er, ed, es),
    unfolded(out, clean_go(Http.blanks.skip(cur), "", clean_skip(cur, ec),
      {==})))

# --- the pass, step by step ---

# the pass from where it stands after `t`, which is what is left to prove
def Then(p: Scan.Parsed, +t: String) -> Type:
  @at: Scan.At -> @i: Inv(at) ->
  @e: {Some{p} == Scan.finish(Scan.walk(t, at)) : Maybe<&2, Scan.Parsed>} ->
    Claim(at, p, String.lines(t))

# a character of the first line
law first.kept:
  for +x: U32
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +e10: {U32.is_eq(x, 10) == False{} : Bool}
  for found: Claim(Scan.First{SCon{Chr{x}, cur}}, p, String.lines(t))
  Claim(Scan.First{cur}, p, String.lines(SCon{Chr{x}, t}))

def first.kept(x, cur, p, t, e10, found):
  (+rest, more) = found
  (+first, both) = more
  (+eg, r) = both
  +next = String.reverse(SCon{Chr{x}, cur})
  +on = String.reverse(cur) ++ SCon{Chr{x}, ""}
  (rest, (first, (Equal.trans(List<&2, String>,
    glue(String.reverse(cur), String.lines(SCon{Chr{x}, t})),
    glue(next, String.lines(t)), first <> rest,
    Equal.trans(List<&2, String>,
      glue(String.reverse(cur), String.lines(SCon{Chr{x}, t})),
      glue(on, String.lines(t)), glue(next, String.lines(t)),
      shift(String.reverse(cur), x, t, e10),
      Equal.cong(String, List<&2, String>, z => glue(z, String.lines(t)), on,
        next, Equal.sym(String, next, on, rev_on(Chr{x}, cur)))), eg), r)))

law first.go:
  for bad: Bool
  for +x: U32
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +e13: {U32.is_eq(x, 13) == False{} : Bool}
  for +eb: {Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)) == bad : Bool}
  for e: {Some{p} == Scan.finish(Scan.walk(t, Scan.first.on(bad, x, cur)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.First{cur}, p, String.lines(SCon{Chr{x}, t}))

def first.go(bad, x, cur, p, t, e13, eb, e, ih):
  match bad:
    case True{}:
      gone(Claim(Scan.First{cur}, p, String.lines(SCon{Chr{x}, t})), p, t, e)
    case False{}:
      first.kept(x, cur, p, t,
        or_false.left(U32.is_eq(x, 10), U32.is_eq(x, 0), eb),
        ih(Scan.First{SCon{Chr{x}, cur}}, Unit{}, e))

# the first line's CR
law first.cr:
  for +x: U32
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +e13: {U32.is_eq(x, 13) == True{} : Bool}
  for found: Claim(Scan.FirstLf{cur}, p, String.lines(t))
  Claim(Scan.First{cur}, p, String.lines(SCon{Chr{x}, t}))

def first.cr(x, cur, p, t, e13, found):
  (+rest, more) = found
  (+el, r) = more
  +line = String.reverse(cur) ++ "\r"
  +first = String.reverse(SCon{'\r', cur})
  (rest, (first, (Equal.trans(List<&2, String>,
    glue(String.reverse(cur), String.lines(SCon{Chr{x}, t})),
    line <> rest, first <> rest,
    cr_line(String.reverse(cur), x, t, rest, e13, el),
    Equal.cong(String, List<&2, String>, z => z <> rest, line, first,
      Equal.sym(String, first, line, rev_on('\r', cur)))), r)))

law first.at:
  for cr: Bool
  for +x: U32
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +eb: {U32.is_eq(x, 13) == cr : Bool}
  for e: {Some{p} == Scan.finish(Scan.walk(t, Scan.first.step(cr, x, cur)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.First{cur}, p, String.lines(SCon{Chr{x}, t}))

def first.at(cr, x, cur, p, t, eb, e, ih):
  match cr:
    case True{}:
      first.cr(x, cur, p, t, eb, ih(Scan.FirstLf{cur}, Unit{}, e))
    case False{}:
      first.go(Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)), x, cur, p, t, eb,
        {==}, e, ih)

# the lines after a line's LF, which the pass reads from a name's start
law after_lf:
  for +p: Scan.Parsed
  for +first: String
  for +acc: List<&2, Http.Header>
  for +x: U32
  for +t: String
  for +e10: {U32.is_eq(x, 10) == True{} : Bool}
  for r: Rest(p, first, acc, glue("", String.lines(t)))
  Broken(p, first, acc, String.lines(SCon{Chr{x}, t}))

def after_lf(p, first, acc, x, t, e10, r):
  +ls = String.lines(t)
  (ls, (Equal.cong(Bool, List<&2, String>,
    b => String.split.fin(Chr{x}, String.split(t, '\n'), b),
    U32.is_eq(x, 10), True{}, e10),
    %glue_none(ls, Trim.split_some(t, '\n')) : Rest(p, first, acc, _)
      r))

law firstlf.at:
  for lf: Bool
  for +x: U32
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +eb: {U32.is_eq(x, 10) == lf : Bool}
  for e: {Some{p} == Scan.finish(Scan.walk(t, Scan.firstlf.step(lf, cur)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.FirstLf{cur}, p, String.lines(SCon{Chr{x}, t}))

def firstlf.at(lf, x, cur, p, t, eb, e, ih):
  match lf:
    case True{}:
      after_lf(p, String.reverse(SCon{'\r', cur}), [], x, t, eb,
        ih(Scan.Name{String.reverse(SCon{'\r', cur}), [], ""}, {==}, e))
    case False{}:
      gone(Claim(Scan.FirstLf{cur}, p, String.lines(SCon{Chr{x}, t})), p, t, e)

law lf.at:
  for lf: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +p: Scan.Parsed
  for +t: String
  for +eb: {U32.is_eq(x, 10) == lf : Bool}
  for e: {Some{p} == Scan.finish(Scan.walk(t, Scan.lf.step(lf, first, acc)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Lf{first, acc}, p, String.lines(SCon{Chr{x}, t}))

def lf.at(lf, x, first, acc, p, t, eb, e, ih):
  match lf:
    case True{}:
      after_lf(p, first, acc, x, t, eb,
        ih(Scan.Name{first, acc, ""}, {==}, e))
    case False{}:
      gone(Claim(Scan.Lf{first, acc}, p, String.lines(SCon{Chr{x}, t})), p, t,
        e)

# a character that is one is not another
law token_like:
  for b: Bool
  for +x: U32
  for +y: U32
  for +z: U32
  for +eb: {U32.is_eq(x, z) == b : Bool}
  for +ey: {U32.is_eq(x, y) == True{} : Bool}
  for +no: {U32.is_eq(y, z) == False{} : Bool}
  {b == False{} : Bool}

def token_like(b, x, y, z, eb, ey, no):
  match b:
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, Equal.trans(Bool,
        False{}, U32.is_eq(x, z), True{},
        Equal.sym(Bool, U32.is_eq(x, z), False{}, Equal.trans(Bool,
          U32.is_eq(x, z), U32.is_eq(y, z), False{},
          Equal.cong(U32, Bool, w => U32.is_eq(w, z), x, y,
            Eq.code_eq_true(x, y, ey)), no)), eb))
    case False{}:
      {==}

law name.colon:
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for cur: String
  for +p: Scan.Parsed
  for +t: String
  for +e58: {U32.is_eq(x, 58) == True{} : Bool}
  for +i: {toks(cur) == True{} : Bool}
  for e: {Some{p} == Scan.finish(Scan.walk(t, Scan.name.end(first, acc, cur)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Name{first, acc, cur}, p, String.lines(SCon{Chr{x}, t}))

def name.colon(x, first, acc, cur, p, t, e58, i, e, ih):
  match cur:
    case SNil{}:
      gone(Claim(Scan.Name{first, acc, ""}, p, String.lines(SCon{Chr{x}, t})),
        p, t, e)
    case SCon{+c, +s}:
      +name = String.reverse(SCon{c, s})
      +named = {(toks_go(SCon{c, s}, "", i, {==}), Trim.go_some(s, c, ""))
        : Named(name)}
      +e10 = token_like(U32.is_eq(x, 10), x, 58, 10, {==}, e58, {==})
      on_line(p, first, acc, name, name ++ SCon{':', ""}, x, t, e10,
        Equal.cong(U32, String, z => name ++ SCon{Chr{z}, ""}, x, 58,
          Eq.code_eq_true(x, 58, e58)),
        ih(Scan.Colon{first, acc, name}, named, e)("")({==}))

law name.char:
  for ok: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +eb: {Scan.name.holds(x) == ok : Bool}
  for +i: {toks(cur) == True{} : Bool}
  for e: {Some{p}
    == Scan.finish(Scan.walk(t, Scan.name.on(ok, x, first, acc, cur)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Name{first, acc, cur}, p, String.lines(SCon{Chr{x}, t}))

def name.char(ok, x, first, acc, cur, p, t, eb, i, e, ih):
  match ok:
    case True{}:
      +e10 = token_not(U32.is_eq(x, 10), x, 10, {==}, {==}, holds.tok(x, eb))
      on_line(p, first, acc, String.reverse(cur),
        String.reverse(SCon{Chr{x}, cur}), x, t, e10,
        Equal.sym(String, String.reverse(SCon{Chr{x}, cur}),
          String.reverse(cur) ++ SCon{Chr{x}, ""}, rev_on(Chr{x}, cur)),
        ih(Scan.Name{first, acc, SCon{Chr{x}, cur}},
          and_both(Scan.name.holds(x), toks(cur), eb, i), e))
    case False{}:
      gone(Claim(Scan.Name{first, acc, cur}, p, String.lines(SCon{Chr{x}, t})),
        p, t, e)

law name.at:
  for colon: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +eb: {U32.is_eq(x, 58) == colon : Bool}
  for +i: {toks(cur) == True{} : Bool}
  for e: {Some{p}
    == Scan.finish(Scan.walk(t, Scan.name.step(colon, x, first, acc, cur)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Name{first, acc, cur}, p, String.lines(SCon{Chr{x}, t}))

def name.at(colon, x, first, acc, cur, p, t, eb, i, e, ih):
  match colon:
    case True{}:
      name.colon(x, first, acc, cur, p, t, eb, i, e, ih)
    case False{}:
      name.char(Scan.name.holds(x), x, first, acc, cur, p, t, {==}, i, e, ih)

# --- after a colon ---

# an empty value's line ended by a CR
law neither:
  for a: Bool
  for b: Bool
  for ea: {a == False{} : Bool}
  for eb: {b == False{} : Bool}
  {Bool.or(a, b) == False{} : Bool}

def neither(a, b, ea, eb):
  match a:
    case True{}:
      ea
    case False{}:
      eb

# an empty value's line, the lines after it read
law colon.ended:
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +p: Scan.Parsed
  for +t: String
  for +e13: {U32.is_eq(x, 13) == True{} : Bool}
  for +named: Named(name)
  for found: Claim(Scan.Lf{first, Http.H{name, ""} <> acc}, p, String.lines(t))
  Claim(Scan.Colon{first, acc, name}, p, String.lines(SCon{Chr{x}, t}))

def colon.ended(x, first, acc, name, p, t, e13, named, found):
  (+rest, more) = found
  (+el, r) = more
  +lead => +el0 =>
    cr_field(p, first, acc, name, lead ++ "\r", "", name ++ SCon{':', lead},
      x, t, rest, e13, el, assoc(name, SCon{':', lead}, "\r"), named,
      empty_read(lead, True{}, el0), {==}, r)

law colon.cr:
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +p: Scan.Parsed
  for +t: String
  for +e13: {U32.is_eq(x, 13) == True{} : Bool}
  for +named: Named(name)
  for e: {Some{p}
    == Scan.finish(Scan.walk(t, Scan.Lf{first, Http.H{name, ""} <> acc}))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Colon{first, acc, name}, p, String.lines(SCon{Chr{x}, t}))

def colon.cr(x, first, acc, name, p, t, e13, named, e, ih):
  colon.ended(x, first, acc, name, p, t, e13, named,
    ih(Scan.Lf{first, Http.H{name, ""} <> acc}, Unit{}, e))

law colon.char:
  for drop: Bool
  for bad: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +p: Scan.Parsed
  for +t: String
  for +e13: {U32.is_eq(x, 13) == False{} : Bool}
  for +ed: {Bool.or(U32.is_eq(x, 32), U32.is_eq(x, 9)) == drop : Bool}
  for +eb: {Bool.or(Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)),
    Char.is_space(Chr{x})) == bad : Bool}
  for +named: Named(name)
  for e: {Some{p}
    == Scan.finish(Scan.walk(t,
      Scan.colon.keep(drop, bad, x, first, acc, name)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Colon{first, acc, name}, p, String.lines(SCon{Chr{x}, t}))

def colon.char(drop, bad, x, first, acc, name, p, t, e13, ed, eb, named, e, ih):
  match drop bad:
    case True{} _:
      +e10 = blank_no_lf(U32.is_eq(x, 10), x, {==}, ed)
      found = ih(Scan.Colon{first, acc, name}, named, e)
      +lead => +el =>
        +more = lead ++ SCon{Chr{x}, ""}
        on_line(p, first, acc, name ++ SCon{':', lead},
          name ++ SCon{':', more}, x, t, e10,
          assoc(name, SCon{':', lead}, SCon{Chr{x}, ""}),
          found(more)(blanks_more(lead, Chr{x}, el, ed)))
    case False{} True{}:
      gone(Claim(Scan.Colon{first, acc, name}, p,
        String.lines(SCon{Chr{x}, t})), p, t, e)
    case False{} False{}:
      +low = Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0))
      +e10 = or_false.left(U32.is_eq(x, 10), U32.is_eq(x, 0),
        or_false.left(low, Char.is_space(Chr{x}), eb))
      +es = or_false.right(low, Char.is_space(Chr{x}), eb)
      +ok = {and_both(Bool.not(Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 10))),
          True{},
          Equal.cong(Bool, Bool, b => Bool.not(b),
            Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 10)), False{},
            neither(U32.is_eq(x, 13), U32.is_eq(x, 10), e13, e10)), {==})
        : {clean(SCon{Chr{x}, ""}) == True{} : Bool}}
      found = ih(Scan.Value{first, acc, name, SCon{Chr{x}, ""}},
        (named, (ok, (Chr{x}, ("", ({==}, es))))), e)
      +lead => +el =>
        on_line(p, first, acc, name ++ SCon{':', lead},
          name ++ SCon{':', lead ++ SCon{Chr{x}, ""}}, x, t, e10,
          assoc(name, SCon{':', lead}, SCon{Chr{x}, ""}), found(lead)(el))

law colon.at:
  for cr: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +p: Scan.Parsed
  for +t: String
  for +eb: {U32.is_eq(x, 13) == cr : Bool}
  for +named: Named(name)
  for e: {Some{p}
    == Scan.finish(Scan.walk(t, Scan.colon.step(cr, x, first, acc, name)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Colon{first, acc, name}, p, String.lines(SCon{Chr{x}, t}))

def colon.at(cr, x, first, acc, name, p, t, eb, named, e, ih):
  match cr:
    case True{}:
      colon.cr(x, first, acc, name, p, t, eb, named, e, ih)
    case False{}:
      colon.char(Bool.or(U32.is_eq(x, 32), U32.is_eq(x, 9)),
        Bool.or(Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)),
          Char.is_space(Chr{x})), x, first, acc, name, p, t, eb, {==}, {==},
        named, e, ih)

# --- in a value ---

# the same, whatever blanks stand before the value
law value.spread:
  for +p: Scan.Parsed
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +cur: String
  for +x: U32
  for +t: String
  for +rest: List<&2, String>
  for +e13: {U32.is_eq(x, 13) == True{} : Bool}
  for +el: {String.lines(t) == "" <> rest : List<&2, String>}
  for +es: {spaced(Http.blanks.skip(cur)) == False{} : Bool}
  for +named: Named(name)
  for +full: Full(cur)
  for r: Rest(p, first,
    Http.H{name, String.reverse(Http.blanks.skip(cur))} <> acc, rest)
  Claim(Scan.Value{first, acc, name, cur}, p, String.lines(SCon{Chr{x}, t}))

def value.spread(
  p,
  first,
  acc,
  name,
  cur,
  x,
  t,
  rest,
  e13,
  el,
  es,
  named,
  full,
  r
):
  +v = String.reverse(Http.blanks.skip(cur))
  +back = String.reverse(cur)
  +lead => +el0 =>
    +rw = lead ++ (back ++ "\r")
    cr_field(p, first, acc, name, rw, v, name ++ SCon{':', lead ++ back}, x, t,
      rest, e13, el, line_text(name, lead, back, "\r"), named,
      pair.one(Read(rw, v), {Http.field.folded(v) == False{} : Bool}, value_read(lead, True{}, cur, el0, full, es)),
      pair.two(Read(rw, v), {Http.field.folded(v) == False{} : Bool},
        value_read(lead, True{}, cur, el0, full, es)), r)

# a value's line, the lines after it read
law value.ended:
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +more: List<&2, Http.Header>
  for +name: String
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +e13: {U32.is_eq(x, 13) == True{} : Bool}
  for +emore: {more == Http.H{name,
    String.reverse(Http.blanks.skip(cur))} <> acc : List<&2, Http.Header>}
  for +es: {spaced(Http.blanks.skip(cur)) == False{} : Bool}
  for +named: Named(name)
  for full: Full(cur)
  for found: Claim(Scan.Lf{first, more}, p, String.lines(t))
  Claim(Scan.Value{first, acc, name, cur}, p, String.lines(SCon{Chr{x}, t}))

def value.ended(
  x,
  first,
  acc,
  more,
  name,
  cur,
  p,
  t,
  e13,
  emore,
  es,
  named,
  full,
  found
):
  (+rest, both) = found
  (+el, r) = both
  value.spread(p, first, acc, name, cur, x, t, rest, e13, el, es, named, full,
    %emore : Rest(p, first, _, rest)
      r)

law value.done:
  for m: Maybe<&2, List<&2, Http.Header>>
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +e13: {U32.is_eq(x, 13) == True{} : Bool}
  for +em: {m == Scan.field.of(acc, name, cur)
    : Maybe<&2, List<&2, Http.Header>>}
  for +named: Named(name)
  for full: Full(cur)
  for e: {Some{p} == Scan.finish(Scan.walk(t, Scan.value.cr(first, m)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Value{first, acc, name, cur}, p, String.lines(SCon{Chr{x}, t}))

def value.done(m, x, first, acc, name, cur, p, t, e13, em, named, full, e, ih):
  match m:
    case None{}:
      gone(Claim(Scan.Value{first, acc, name, cur}, p,
        String.lines(SCon{Chr{x}, t})), p, t, e)
    case Some{+more}:
      value.ended(x, first, acc, more, name, cur, p, t, e13,
        pair.one({more == Http.H{name,
            String.reverse(Http.blanks.skip(cur))} <> acc
            : List<&2, Http.Header>},
          {spaced(Http.blanks.skip(cur)) == False{} : Bool}, took(Http.blanks.skip(cur), acc, name, more, em)),
        pair.two({more == Http.H{name,
            String.reverse(Http.blanks.skip(cur))} <> acc
            : List<&2, Http.Header>},
          {spaced(Http.blanks.skip(cur)) == False{} : Bool},
          took(Http.blanks.skip(cur), acc, name, more, em)),
        named, full, ih(Scan.Lf{first, more}, Unit{}, e))

law value.char:
  for bad: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +e13: {U32.is_eq(x, 13) == False{} : Bool}
  for +eb: {Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)) == bad : Bool}
  for +named: Named(name)
  for full: Full(cur)
  for e: {Some{p}
    == Scan.finish(Scan.walk(t,
      Scan.value.on(bad, x, first, acc, name, cur)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Value{first, acc, name, cur}, p, String.lines(SCon{Chr{x}, t}))

def value.char(bad, x, first, acc, name, cur, p, t, e13, eb, named, full, e, ih):
  match bad:
    case True{}:
      gone(Claim(Scan.Value{first, acc, name, cur}, p,
        String.lines(SCon{Chr{x}, t})), p, t, e)
    case False{}:
      (+ec, shape) = full
      (+d, shape2) = shape
      (+v, both) = shape2
      (+er, +ed) = both
      +e10 = or_false.left(U32.is_eq(x, 10), U32.is_eq(x, 0), eb)
      +ok = {and_both(Bool.not(Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 10))),
          clean(cur),
          Equal.cong(Bool, Bool, b => Bool.not(b),
            Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 10)), False{},
            neither(U32.is_eq(x, 13), U32.is_eq(x, 10), e13, e10)), ec)
        : {clean(SCon{Chr{x}, cur}) == True{} : Bool}}
      +next = {SCon{Chr{x}, cur} : String}
      +eon = rev_on(Chr{x}, cur)
      +ev = Equal.trans(String, String.reverse(next),
        String.reverse(cur) ++ SCon{Chr{x}, ""}, SCon{d, v ++ SCon{Chr{x}, ""}},
        eon, Equal.cong(String, String, z => z ++ SCon{Chr{x}, ""},
          String.reverse(cur), SCon{d, v}, er))
      found = ih(Scan.Value{first, acc, name, next},
        (named, (ok, (d, (v ++ SCon{Chr{x}, ""}, (ev, ed))))), e)
      +lead => +el =>
        +back = String.reverse(cur)
        on_line(p, first, acc, name ++ SCon{':', lead ++ back},
          name ++ SCon{':', lead ++ String.reverse(next)}, x, t, e10,
          Equal.trans(String,
            (name ++ SCon{':', lead ++ back}) ++ SCon{Chr{x}, ""},
            name ++ SCon{':', lead ++ (back ++ SCon{Chr{x}, ""})},
            name ++ SCon{':', lead ++ String.reverse(next)},
            line_text(name, lead, back, SCon{Chr{x}, ""}),
            Equal.cong(String, String, z => name ++ SCon{':', lead ++ z},
              back ++ SCon{Chr{x}, ""}, String.reverse(next),
              Equal.sym(String, String.reverse(next),
                back ++ SCon{Chr{x}, ""}, eon))), found(lead)(el))

law value.at:
  for cr: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +cur: String
  for +p: Scan.Parsed
  for +t: String
  for +eb: {U32.is_eq(x, 13) == cr : Bool}
  for +named: Named(name)
  for full: Full(cur)
  for e: {Some{p}
    == Scan.finish(Scan.walk(t,
      Scan.value.step(cr, x, first, acc, name, cur)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(Scan.Value{first, acc, name, cur}, p, String.lines(SCon{Chr{x}, t}))

def value.at(cr, x, first, acc, name, cur, p, t, eb, named, full, e, ih):
  match cr:
    case True{}:
      value.done(Scan.field.of(acc, name, cur), x, first, acc, name, cur, p, t,
        eb, {==}, named, full, e, ih)
    case False{}:
      value.char(Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)), x, first, acc,
        name, cur, p, t, eb, {==}, named, full, e, ih)

# --- the end ---

def parsed.get(m: Maybe<&2, Scan.Parsed>, d: Scan.Parsed) -> Scan.Parsed:
  match m:
    case None{}:
      d
    case Some{p}:
      p

# the last line's value
law value.last:
  for +first: String
  for +acc: List<&2, Http.Header>
  for +more: List<&2, Http.Header>
  for +name: String
  for +cur: String
  for +p: Scan.Parsed
  for +emore: {more == Http.H{name,
    String.reverse(Http.blanks.skip(cur))} <> acc : List<&2, Http.Header>}
  for +es: {spaced(Http.blanks.skip(cur)) == False{} : Bool}
  for +named: Named(name)
  for +full: Full(cur)
  for e: {Some{p}
    == Some{Scan.Parsed{first, List.reverse(&2, Http.Header, more)}}
    : Maybe<&2, Scan.Parsed>}
  Claim(Scan.Value{first, acc, name, cur}, p, [""])

def value.last(first, acc, more, name, cur, p, emore, es, named, full, e):
  +v = String.reverse(Http.blanks.skip(cur))
  +back = String.reverse(cur)
  +ep = Equal.trans(Scan.Parsed, p,
    Scan.Parsed{first, List.reverse(&2, Http.Header, more)},
    Scan.Parsed{first, List.reverse(&2, Http.Header, Http.H{name, v} <> acc)},
    Equal.cong(Maybe<&2, Scan.Parsed>, Scan.Parsed, z => parsed.get(z, p),
      Some{p}, Some{Scan.Parsed{first,
        List.reverse(&2, Http.Header, more)}}, e),
    Equal.cong(List<&2, Http.Header>, Scan.Parsed,
      z => Scan.Parsed{first, List.reverse(&2, Http.Header, z)}, more,
      Http.H{name, v} <> acc, emore))
  +lead => +el0 =>
    +rw = lead ++ (back ++ "")
    last(p, first, acc, name, rw, v, (name ++ SCon{':', lead ++ back}) ++ "",
      line_text(name, lead, back, ""), named,
      pair.one(Read(rw, v), {Http.field.folded(v) == False{} : Bool}, value_read(lead, False{}, cur, el0, full, es)),
      pair.two(Read(rw, v), {Http.field.folded(v) == False{} : Bool},
        value_read(lead, False{}, cur, el0, full, es)),
      ep)

law value.end:
  for m: Maybe<&2, List<&2, Http.Header>>
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +cur: String
  for +p: Scan.Parsed
  for +em: {m == Scan.field.of(acc, name, cur)
    : Maybe<&2, List<&2, Http.Header>>}
  for +named: Named(name)
  for full: Full(cur)
  for e: {Some{p} == Scan.parsed.of(first, m) : Maybe<&2, Scan.Parsed>}
  Claim(Scan.Value{first, acc, name, cur}, p, [""])

def value.end(m, first, acc, name, cur, p, em, named, full, e):
  match m:
    case None{}:
      none_some(Claim(Scan.Value{first, acc, name, cur}, p, [""]), p, None{},
        e, {==})
    case Some{+more}:
      value.last(first, acc, more, name, cur, p,
        pair.one({more == Http.H{name,
            String.reverse(Http.blanks.skip(cur))} <> acc
            : List<&2, Http.Header>},
          {spaced(Http.blanks.skip(cur)) == False{} : Bool}, took(Http.blanks.skip(cur), acc, name, more, em)),
        pair.two({more == Http.H{name,
            String.reverse(Http.blanks.skip(cur))} <> acc
            : List<&2, Http.Header>},
          {spaced(Http.blanks.skip(cur)) == False{} : Bool},
          took(Http.blanks.skip(cur), acc, name, more, em)),
        named, full, e)

law ends:
  for at: Scan.At
  for +p: Scan.Parsed
  for i: Inv(at)
  for e: {Some{p} == Scan.finish(at) : Maybe<&2, Scan.Parsed>}
  Claim(at, p, [""])

def ends(at, p, i, e):
  match at:
    case Scan.First{+cur}:
      +line = String.reverse(cur)
      ([], (line, (Equal.cong(String, List<&2, String>, z => [z], line ++ "",
        line, Trim.app_nil(line)),
        (Equal.cong(Maybe<&2, Scan.Parsed>, Scan.Parsed,
          z => parsed.get(z, p), Some{p}, Some{Scan.Parsed{line, []}}, e),
          Unit{}))))
    case Scan.Colon{+first, +acc, +name}:
      named = i
      +ep = Equal.cong(Maybe<&2, Scan.Parsed>, Scan.Parsed,
        z => parsed.get(z, p), Some{p},
        Some{Scan.Parsed{first,
          List.reverse(&2, Http.Header, Http.H{name, ""} <> acc)}}, e)
      +lead => +el0 =>
        last(p, first, acc, name, lead ++ "", "",
          (name ++ SCon{':', lead}) ++ "",
          assoc(name, SCon{':', lead}, ""), named,
          empty_read(lead, False{}, el0), {==}, ep)
    case Scan.Value{+first, +acc, +name, +cur}:
      (+named, full) = i
      value.end(Scan.field.of(acc, name, cur), first, acc, name, cur, p, {==},
        named, full, e)
    case Scan.FirstLf{cur}:
      none_some(Claim(Scan.FirstLf{cur}, p, [""]), p, None{}, e, {==})
    case Scan.Name{first, acc, cur}:
      none_some(Claim(Scan.Name{first, acc, cur}, p, [""]), p, None{}, e,
        {==})
    case Scan.Lf{first, acc}:
      none_some(Claim(Scan.Lf{first, acc}, p, [""]), p, None{}, e, {==})
    case Scan.Dead{}:
      Unit{}

# one character, from wherever the pass stands
law stepped:
  for at: Scan.At
  for +x: U32
  for +p: Scan.Parsed
  for +t: String
  for i: Inv(at)
  for e: {Some{p} == Scan.finish(Scan.walk(t, Scan.step(at, x)))
    : Maybe<&2, Scan.Parsed>}
  for ih: Then(p, t)
  Claim(at, p, String.lines(SCon{Chr{x}, t}))

def stepped(at, x, p, t, i, e, ih):
  match at:
    case Scan.First{cur}:
      first.at(U32.is_eq(x, 13), x, cur, p, t, {==}, e, ih)
    case Scan.FirstLf{cur}:
      firstlf.at(U32.is_eq(x, 10), x, cur, p, t, {==}, e, ih)
    case Scan.Name{first, acc, cur}:
      name.at(U32.is_eq(x, 58), x, first, acc, cur, p, t, {==}, i, e, ih)
    case Scan.Colon{first, acc, name}:
      colon.at(U32.is_eq(x, 13), x, first, acc, name, p, t, {==}, i, e, ih)
    case Scan.Value{first, acc, name, cur}:
      (named, full) = i
      value.at(U32.is_eq(x, 13), x, first, acc, name, cur, p, t, {==}, named,
        full, e, ih)
    case Scan.Lf{first, acc}:
      lf.at(U32.is_eq(x, 10), x, first, acc, p, t, {==}, e, ih)
    case Scan.Dead{}:
      Unit{}

# the pass from anywhere to the head's end
law walked:
  for s: String
  for at: Scan.At
  for +p: Scan.Parsed
  for i: Inv(at)
  for e: {Some{p} == Scan.finish(Scan.walk(s, at)) : Maybe<&2, Scan.Parsed>}
  Claim(at, p, String.lines(s))

def walked(s, at, p, i, e):
  match s:
    case SNil{}:
      ends(at, p, i, e)
    case SCon{Chr{+x}, +t}:
      stepped(at, x, p, t, i, e, a => j => f => walked(t, a, p, j, f))

# the pass's finding at the head's start, of the head's lines
law lines.found:
  for +before: String
  for +p: Scan.Parsed
  for found: Claim(Scan.First{""}, p, String.lines(before))
  Found(p, String.lines(before))

def lines.found(before, p, found):
  (+rest, more) = found
  (+first, both) = more
  (+eg, r) = both
  (rest, (first, (Equal.trans(List<&2, String>, String.lines(before),
    glue("", String.lines(before)), first <> rest,
    Equal.sym(List<&2, String>, glue("", String.lines(before)),
      String.lines(before),
      glue_none(String.lines(before), Trim.split_some(before, '\n'))), eg),
    r)))

# LAW: the lines of a head the pass reads: its first is the one read, and the
# others are fields, those read
law scanned:
  for +before: String
  for +p: Scan.Parsed
  for e: {Some{p} == Scan.scan(before) : Maybe<&2, Scan.Parsed>}
  Found(p, String.lines(before))

def scanned(before, p, e):
  lines.found(before, p, walked(before, Scan.First{""}, p, Unit{}, e))

# --- the head's characters (CR, LF, NUL and a line that starts blank) ---

# whether the pass has just read a CR
def after_cr(at: Scan.At) -> Bool:
  match at:
    case Scan.FirstLf{_cur}:
      True{}
    case Scan.Lf{_first, _acc}:
      True{}
    case _:
      False{}

# whether it stands where a line starts
def at_start(at: Scan.At) -> Bool:
  match at:
    case Scan.Name{_first, _acc, cur}:
      String.is_empty(cur)
    case _:
      False{}

# no CR without its LF and no NUL, no line after the first that starts blank,
# and no LF without its CR
def Plain(+at: Scan.At, +s: String) -> Data:
  +Sigma<{Http.head.stray(s, after_cr(at)) == False{} : Bool}, _ =>
    +Sigma<{Http.head.folded(s, at_start(at)) == False{} : Bool},
      _ => {Next.next.lines(s, after_cr(at)) == True{} : Bool}>>

# what one character must be for the pass to go on: `cr` and `start` say what
# it stood after, `ncr` and `nstart` where it stands now
def Fine(
  +cr: Bool,
  +start: Bool,
  +blank: Bool,
  +ncr: Bool,
  +nstart: Bool,
  +x0: Bool,
  +x10: Bool,
  +x13: Bool
) -> Data:
  +Sigma<{Bool.or(x0, Bool.and(cr, Bool.not(x10))) == False{} : Bool}, _ =>
    +Sigma<{Bool.and(start, blank) == False{} : Bool}, _ =>
      +Sigma<{Bool.or(cr, Bool.not(x10)) == True{} : Bool}, _ =>
        +Sigma<{ncr == x13 : Bool}, _ => {nstart == x10 : Bool}>>>>

def Stepped(+at: Scan.At, +x: U32) -> Data:
  Fine(after_cr(at), at_start(at), Http.blank(Chr{x}),
    after_cr(Scan.step(at, x)), at_start(Scan.step(at, x)), U32.is_eq(x, 0),
    U32.is_eq(x, 10), U32.is_eq(x, 13))

# a character inside a line
law inside:
  for +start: Bool
  for +blank: Bool
  for +ncr: Bool
  for +nstart: Bool
  for +x0: Bool
  for +x10: Bool
  for +x13: Bool
  for +e0: {x0 == False{} : Bool}
  for +e10: {x10 == False{} : Bool}
  for +eb: {Bool.and(start, blank) == False{} : Bool}
  for +ec: {ncr == x13 : Bool}
  for +es: {nstart == False{} : Bool}
  Fine(False{}, start, blank, ncr, nstart, x0, x10, x13)

def inside(start, blank, ncr, nstart, x0, x10, x13, e0, e10, eb, ec, es):
  (Equal.trans(Bool, Bool.or(x0, False{}), Bool.or(False{}, False{}), False{},
    Equal.cong(Bool, Bool, b => Bool.or(b, False{}), x0, False{}, e0), {==}),
    (eb, (Equal.cong(Bool, Bool, b => Bool.not(b), x10, False{}, e10), (ec,
      Equal.trans(Bool, nstart, False{}, x10, es,
        Equal.sym(Bool, x10, False{}, e10))))))

# the LF after a CR
law ending:
  for +blank: Bool
  for +x0: Bool
  for +x10: Bool
  for +x13: Bool
  for +e0: {x0 == False{} : Bool}
  for +e10: {x10 == True{} : Bool}
  for +e13: {x13 == False{} : Bool}
  Fine(True{}, False{}, blank, False{}, True{}, x0, x10, x13)

def ending(blank, x0, x10, x13, e0, e10, e13):
  (Equal.trans(Bool, Bool.or(x0, Bool.not(x10)),
    Bool.or(False{}, Bool.not(True{})), False{},
    Equal.trans(Bool, Bool.or(x0, Bool.not(x10)),
      Bool.or(False{}, Bool.not(x10)), Bool.or(False{}, Bool.not(True{})),
      Equal.cong(Bool, Bool, b => Bool.or(b, Bool.not(x10)), x0, False{}, e0),
      Equal.cong(Bool, Bool, b => Bool.or(False{}, Bool.not(b)), x10, True{},
        e10)), {==}),
    ({==}, ({==}, (Equal.sym(Bool, x13, False{}, e13),
      Equal.sym(Bool, x10, True{}, e10)))))

# whether the pass has given up
def given(at: Scan.At) -> Bool:
  match at:
    case Scan.Dead{}:
      True{}
    case _:
      False{}

# the same character as a known one is not another
law not_code:
  for +x: U32
  for +y: U32
  for +z: U32
  for +e: {U32.is_eq(x, y) == True{} : Bool}
  for +n: {U32.is_eq(y, z) == False{} : Bool}
  {U32.is_eq(x, z) == False{} : Bool}

def not_code(x, y, z, e, n):
  token_like(U32.is_eq(x, z), x, y, z, {==}, e, n)

# a space or a tab is not another character
law not_blank:
  for b: Bool
  for +x: U32
  for +z: U32
  for +eb: {U32.is_eq(x, 32) == b : Bool}
  for +e: {Bool.or(b, U32.is_eq(x, 9)) == True{} : Bool}
  for +n: {U32.is_eq(32, z) == False{} : Bool}
  for +m: {U32.is_eq(9, z) == False{} : Bool}
  {U32.is_eq(x, z) == False{} : Bool}

def not_blank(b, x, z, eb, e, n, m):
  match b:
    case True{}:
      not_code(x, 32, z, eb, n)
    case False{}:
      not_code(x, 9, z, e, m)

# and a token's character is neither
law token_no_blank:
  for +x: U32
  for +e: {Safe.tchar.quick(x) == True{} : Bool}
  {Http.blank(Chr{x}) == False{} : Bool}

def token_no_blank(x, e):
  neither(U32.is_eq(x, 32), U32.is_eq(x, 9),
    token_not(U32.is_eq(x, 32), x, 32, {==}, {==}, e),
    token_not(U32.is_eq(x, 9), x, 9, {==}, {==}, e))

law fine.first_on:
  for bad: Bool
  for +x: U32
  for +cur: String
  for +e13: {U32.is_eq(x, 13) == False{} : Bool}
  for +eb: {Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)) == bad : Bool}
  for e: {given(Scan.first.on(bad, x, cur)) == False{} : Bool}
  Fine(False{}, False{}, Http.blank(Chr{x}),
    after_cr(Scan.first.on(bad, x, cur)), at_start(Scan.first.on(bad, x, cur)),
    U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.first_on(bad, x, cur, e13, eb, e):
  match bad:
    case True{}:
      lost(Fine(False{}, False{}, Http.blank(Chr{x}), False{}, False{},
        U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13)), e)
    case False{}:
      inside(False{}, Http.blank(Chr{x}), False{}, False{}, U32.is_eq(x, 0),
        U32.is_eq(x, 10), U32.is_eq(x, 13),
        or_false.right(U32.is_eq(x, 10), U32.is_eq(x, 0), eb),
        or_false.left(U32.is_eq(x, 10), U32.is_eq(x, 0), eb), {==},
        Equal.sym(Bool, U32.is_eq(x, 13), False{}, e13), {==})

law fine.first:
  for cr: Bool
  for +x: U32
  for +cur: String
  for +eb: {U32.is_eq(x, 13) == cr : Bool}
  for e: {given(Scan.first.step(cr, x, cur)) == False{} : Bool}
  Fine(False{}, False{}, Http.blank(Chr{x}),
    after_cr(Scan.first.step(cr, x, cur)),
    at_start(Scan.first.step(cr, x, cur)), U32.is_eq(x, 0), U32.is_eq(x, 10),
    U32.is_eq(x, 13))

def fine.first(cr, x, cur, eb, e):
  match cr:
    case True{}:
      inside(False{}, Http.blank(Chr{x}), True{}, False{}, U32.is_eq(x, 0),
        U32.is_eq(x, 10), U32.is_eq(x, 13), not_code(x, 13, 0, eb, {==}),
        not_code(x, 13, 10, eb, {==}), {==},
        Equal.sym(Bool, U32.is_eq(x, 13), True{}, eb), {==})
    case False{}:
      fine.first_on(Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)), x, cur, eb,
        {==}, e)

law fine.firstlf:
  for lf: Bool
  for +x: U32
  for +cur: String
  for +eb: {U32.is_eq(x, 10) == lf : Bool}
  for e: {given(Scan.firstlf.step(lf, cur)) == False{} : Bool}
  Fine(True{}, False{}, Http.blank(Chr{x}),
    after_cr(Scan.firstlf.step(lf, cur)), at_start(Scan.firstlf.step(lf, cur)),
    U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.firstlf(lf, x, cur, eb, e):
  match lf:
    case True{}:
      ending(Http.blank(Chr{x}), U32.is_eq(x, 0), U32.is_eq(x, 10),
        U32.is_eq(x, 13), not_code(x, 10, 0, eb, {==}), eb,
        not_code(x, 10, 13, eb, {==}))
    case False{}:
      lost(Fine(True{}, False{}, Http.blank(Chr{x}), False{}, False{},
        U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13)), e)

law fine.lf:
  for lf: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +eb: {U32.is_eq(x, 10) == lf : Bool}
  for e: {given(Scan.lf.step(lf, first, acc)) == False{} : Bool}
  Fine(True{}, False{}, Http.blank(Chr{x}),
    after_cr(Scan.lf.step(lf, first, acc)),
    at_start(Scan.lf.step(lf, first, acc)), U32.is_eq(x, 0), U32.is_eq(x, 10),
    U32.is_eq(x, 13))

def fine.lf(lf, x, first, acc, eb, e):
  match lf:
    case True{}:
      ending(Http.blank(Chr{x}), U32.is_eq(x, 0), U32.is_eq(x, 10),
        U32.is_eq(x, 13), not_code(x, 10, 0, eb, {==}), eb,
        not_code(x, 10, 13, eb, {==}))
    case False{}:
      lost(Fine(True{}, False{}, Http.blank(Chr{x}), False{}, False{},
        U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13)), e)

law fine.name_end:
  for cur: String
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +e58: {U32.is_eq(x, 58) == True{} : Bool}
  for e: {given(Scan.name.end(first, acc, cur)) == False{} : Bool}
  Fine(False{}, String.is_empty(cur), Http.blank(Chr{x}),
    after_cr(Scan.name.end(first, acc, cur)),
    at_start(Scan.name.end(first, acc, cur)), U32.is_eq(x, 0),
    U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.name_end(cur, x, first, acc, e58, e):
  match cur:
    case SNil{}:
      lost(Fine(False{}, True{}, Http.blank(Chr{x}), False{}, False{},
        U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13)), e)
    case SCon{_, _}:
      inside(False{}, Http.blank(Chr{x}), False{}, False{}, U32.is_eq(x, 0),
        U32.is_eq(x, 10), U32.is_eq(x, 13), not_code(x, 58, 0, e58, {==}),
        not_code(x, 58, 10, e58, {==}), {==},
        Equal.sym(Bool, U32.is_eq(x, 13), False{},
          not_code(x, 58, 13, e58, {==})), {==})

law and_no:
  for a: Bool
  for +b: Bool
  for +e: {b == False{} : Bool}
  {Bool.and(a, b) == False{} : Bool}

def and_no(a, b, e):
  match a:
    case True{}:
      e
    case False{}:
      {==}

law fine.name_on:
  for ok: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +cur: String
  for +eo: {Scan.name.holds(x) == ok : Bool}
  for e: {given(Scan.name.on(ok, x, first, acc, cur)) == False{} : Bool}
  Fine(False{}, String.is_empty(cur), Http.blank(Chr{x}),
    after_cr(Scan.name.on(ok, x, first, acc, cur)),
    at_start(Scan.name.on(ok, x, first, acc, cur)), U32.is_eq(x, 0),
    U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.name_on(ok, x, first, acc, cur, eo, e):
  match ok:
    case True{}:
      +tk = holds.tok(x, eo)
      +nb = token_no_blank(x, tk)
      inside(String.is_empty(cur), Http.blank(Chr{x}), False{}, False{},
        U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13),
        token_not(U32.is_eq(x, 0), x, 0, {==}, {==}, tk),
        token_not(U32.is_eq(x, 10), x, 10, {==}, {==}, tk),
        and_no(String.is_empty(cur), Http.blank(Chr{x}), nb),
        Equal.sym(Bool, U32.is_eq(x, 13), False{},
          token_not(U32.is_eq(x, 13), x, 13, {==}, {==}, tk)), {==})
    case False{}:
      lost(Fine(False{}, String.is_empty(cur), Http.blank(Chr{x}), False{},
        False{}, U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13)), e)

law fine.name:
  for colon: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +cur: String
  for +eb: {U32.is_eq(x, 58) == colon : Bool}
  for e: {given(Scan.name.step(colon, x, first, acc, cur)) == False{} : Bool}
  Fine(False{}, String.is_empty(cur), Http.blank(Chr{x}),
    after_cr(Scan.name.step(colon, x, first, acc, cur)),
    at_start(Scan.name.step(colon, x, first, acc, cur)), U32.is_eq(x, 0),
    U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.name(colon, x, first, acc, cur, eb, e):
  match colon:
    case True{}:
      fine.name_end(cur, x, first, acc, eb, e)
    case False{}:
      fine.name_on(Scan.name.holds(x), x, first, acc, cur, {==}, e)

law fine.keep:
  for drop: Bool
  for bad: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +e13: {U32.is_eq(x, 13) == False{} : Bool}
  for +ed: {Bool.or(U32.is_eq(x, 32), U32.is_eq(x, 9)) == drop : Bool}
  for +eb: {Bool.or(Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)),
    Char.is_space(Chr{x})) == bad : Bool}
  for e: {given(Scan.colon.keep(drop, bad, x, first, acc, name)) == False{}
    : Bool}
  Fine(False{}, False{}, Http.blank(Chr{x}),
    after_cr(Scan.colon.keep(drop, bad, x, first, acc, name)),
    at_start(Scan.colon.keep(drop, bad, x, first, acc, name)),
    U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.keep(drop, bad, x, first, acc, name, e13, ed, eb, e):
  match drop bad:
    case True{} _:
      inside(False{}, Http.blank(Chr{x}), False{}, False{}, U32.is_eq(x, 0),
        U32.is_eq(x, 10), U32.is_eq(x, 13),
        not_blank(U32.is_eq(x, 32), x, 0, {==}, ed, {==}, {==}),
        not_blank(U32.is_eq(x, 32), x, 10, {==}, ed, {==}, {==}), {==},
        Equal.sym(Bool, U32.is_eq(x, 13), False{}, e13), {==})
    case False{} True{}:
      lost(Fine(False{}, False{}, Http.blank(Chr{x}), False{}, False{},
        U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13)), e)
    case False{} False{}:
      +low = Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0))
      +elow = or_false.left(low, Char.is_space(Chr{x}), eb)
      inside(False{}, Http.blank(Chr{x}), False{}, False{}, U32.is_eq(x, 0),
        U32.is_eq(x, 10), U32.is_eq(x, 13),
        or_false.right(U32.is_eq(x, 10), U32.is_eq(x, 0), elow),
        or_false.left(U32.is_eq(x, 10), U32.is_eq(x, 0), elow), {==},
        Equal.sym(Bool, U32.is_eq(x, 13), False{}, e13), {==})

# a line's end after a value
law fine.cr:
  for m: Maybe<&2, List<&2, Http.Header>>
  for +x: U32
  for +first: String
  for +e13: {U32.is_eq(x, 13) == True{} : Bool}
  for e: {given(Scan.value.cr(first, m)) == False{} : Bool}
  Fine(False{}, False{}, Http.blank(Chr{x}),
    after_cr(Scan.value.cr(first, m)), at_start(Scan.value.cr(first, m)),
    U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.cr(m, x, first, e13, e):
  match m:
    case None{}:
      lost(Fine(False{}, False{}, Http.blank(Chr{x}), False{}, False{},
        U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13)), e)
    case Some{_}:
      inside(False{}, Http.blank(Chr{x}), True{}, False{}, U32.is_eq(x, 0),
        U32.is_eq(x, 10), U32.is_eq(x, 13), not_code(x, 13, 0, e13, {==}),
        not_code(x, 13, 10, e13, {==}), {==},
        Equal.sym(Bool, U32.is_eq(x, 13), True{}, e13), {==})

law fine.colon:
  for cr: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +eb: {U32.is_eq(x, 13) == cr : Bool}
  for e: {given(Scan.colon.step(cr, x, first, acc, name)) == False{} : Bool}
  Fine(False{}, False{}, Http.blank(Chr{x}),
    after_cr(Scan.colon.step(cr, x, first, acc, name)),
    at_start(Scan.colon.step(cr, x, first, acc, name)), U32.is_eq(x, 0),
    U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.colon(cr, x, first, acc, name, eb, e):
  match cr:
    case True{}:
      fine.cr(Scan.field.of(acc, name, ""), x, first, eb, e)
    case False{}:
      fine.keep(Bool.or(U32.is_eq(x, 32), U32.is_eq(x, 9)),
        Bool.or(Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)),
          Char.is_space(Chr{x})), x, first, acc, name, eb, {==}, {==}, e)

law fine.on:
  for bad: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +cur: String
  for +e13: {U32.is_eq(x, 13) == False{} : Bool}
  for +eb: {Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)) == bad : Bool}
  for e: {given(Scan.value.on(bad, x, first, acc, name, cur)) == False{}
    : Bool}
  Fine(False{}, False{}, Http.blank(Chr{x}),
    after_cr(Scan.value.on(bad, x, first, acc, name, cur)),
    at_start(Scan.value.on(bad, x, first, acc, name, cur)), U32.is_eq(x, 0),
    U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.on(bad, x, first, acc, name, cur, e13, eb, e):
  match bad:
    case True{}:
      lost(Fine(False{}, False{}, Http.blank(Chr{x}), False{}, False{},
        U32.is_eq(x, 0), U32.is_eq(x, 10), U32.is_eq(x, 13)), e)
    case False{}:
      inside(False{}, Http.blank(Chr{x}), False{}, False{}, U32.is_eq(x, 0),
        U32.is_eq(x, 10), U32.is_eq(x, 13),
        or_false.right(U32.is_eq(x, 10), U32.is_eq(x, 0), eb),
        or_false.left(U32.is_eq(x, 10), U32.is_eq(x, 0), eb), {==},
        Equal.sym(Bool, U32.is_eq(x, 13), False{}, e13), {==})

law fine.value:
  for cr: Bool
  for +x: U32
  for +first: String
  for +acc: List<&2, Http.Header>
  for +name: String
  for +cur: String
  for +eb: {U32.is_eq(x, 13) == cr : Bool}
  for e: {given(Scan.value.step(cr, x, first, acc, name, cur)) == False{}
    : Bool}
  Fine(False{}, False{}, Http.blank(Chr{x}),
    after_cr(Scan.value.step(cr, x, first, acc, name, cur)),
    at_start(Scan.value.step(cr, x, first, acc, name, cur)), U32.is_eq(x, 0),
    U32.is_eq(x, 10), U32.is_eq(x, 13))

def fine.value(cr, x, first, acc, name, cur, eb, e):
  match cr:
    case True{}:
      fine.cr(Scan.field.of(acc, name, cur), x, first, eb, e)
    case False{}:
      fine.on(Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)), x, first, acc, name,
        cur, eb, {==}, e)

# every step that does not give up
law fine:
  for at: Scan.At
  for +x: U32
  for e: {given(Scan.step(at, x)) == False{} : Bool}
  Stepped(at, x)

def fine(at, x, e):
  match at:
    case Scan.First{cur}:
      fine.first(U32.is_eq(x, 13), x, cur, {==}, e)
    case Scan.FirstLf{cur}:
      fine.firstlf(U32.is_eq(x, 10), x, cur, {==}, e)
    case Scan.Name{first, acc, cur}:
      fine.name(U32.is_eq(x, 58), x, first, acc, cur, {==}, e)
    case Scan.Colon{first, acc, name}:
      fine.colon(U32.is_eq(x, 13), x, first, acc, name, {==}, e)
    case Scan.Value{first, acc, name, cur}:
      fine.value(U32.is_eq(x, 13), x, first, acc, name, cur, {==}, e)
    case Scan.Lf{first, acc}:
      fine.lf(U32.is_eq(x, 10), x, first, acc, {==}, e)
    case Scan.Dead{}:
      lost(Stepped(Scan.Dead{}, x), e)

# a pass that reads a head has given up nowhere on the way
law going:
  for at: Scan.At
  for +p: Scan.Parsed
  for +t: String
  for e: {Some{p} == Scan.finish(Scan.walk(t, at)) : Maybe<&2, Scan.Parsed>}
  {given(at) == False{} : Bool}

def going(at, p, t, e):
  match at:
    case Scan.Dead{}:
      gone({True{} == False{} : Bool}, p, t, e)
    case Scan.First{_}:
      {==}
    case Scan.FirstLf{_}:
      {==}
    case Scan.Name{_, _, _}:
      {==}
    case Scan.Colon{_, _, _}:
      {==}
    case Scan.Value{_, _, _, _}:
      {==}
    case Scan.Lf{_, _}:
      {==}

# at the head's end nothing is left open
law plain.end:
  for at: Scan.At
  for +p: Scan.Parsed
  for e: {Some{p} == Scan.finish(at) : Maybe<&2, Scan.Parsed>}
  Plain(at, "")

def plain.end(at, p, e):
  match at:
    case Scan.First{_}:
      ({==}, ({==}, {==}))
    case Scan.Colon{_, _, _}:
      ({==}, ({==}, {==}))
    case Scan.Value{_, _, _, _}:
      ({==}, ({==}, {==}))
    case Scan.FirstLf{+cur}:
      none_some(Plain(Scan.FirstLf{cur}, ""), p, None{}, e, {==})
    case Scan.Name{+first, +acc, +cur}:
      none_some(Plain(Scan.Name{first, acc, cur}, ""), p, None{}, e, {==})
    case Scan.Lf{+first, +acc}:
      none_some(Plain(Scan.Lf{first, acc}, ""), p, None{}, e, {==})
    case Scan.Dead{}:
      none_some(Plain(Scan.Dead{}, ""), p, None{}, e, {==})

law plain.step:
  for +at: Scan.At
  for +x: U32
  for +t: String
  for fine: Stepped(at, x)
  for rest: Plain(Scan.step(at, x), t)
  Plain(at, SCon{Chr{x}, t})

def plain.step(at, x, t, fine, rest):
  (+e1, f1) = fine
  (+e2, f2) = f1
  (+e3, f3) = f2
  (+e4, +e5) = f3
  (+r1, r2) = rest
  (+r3, +r4) = r2
  +cr = after_cr(at)
  +start = at_start(at)
  +next = Scan.step(at, x)
  +x13 = U32.is_eq(x, 13)
  +x10 = U32.is_eq(x, 10)
  (Equal.trans(Bool, Http.head.stray(SCon{Chr{x}, t}, cr),
      Http.head.stray(t, x13), False{},
      Equal.cong(Bool, Bool,
        b => Http.search.step(b, _u => Http.head.stray(t, x13)),
        Bool.or(U32.is_eq(x, 0), Bool.and(cr, Bool.not(x10))), False{}, e1),
      Equal.trans(Bool, Http.head.stray(t, x13),
        Http.head.stray(t, after_cr(next)), False{},
        Equal.cong(Bool, Bool, b => Http.head.stray(t, b), x13, after_cr(next),
          Equal.sym(Bool, after_cr(next), x13, e4)), r1)),
    (Equal.trans(Bool, Http.head.folded(SCon{Chr{x}, t}, start),
        Http.head.folded(t, x10), False{},
        Equal.cong(Bool, Bool,
          b => Http.search.step(b, _u => Http.head.folded(t, x10)),
          Bool.and(start, Http.blank(Chr{x})), False{}, e2),
        Equal.trans(Bool, Http.head.folded(t, x10),
          Http.head.folded(t, at_start(next)), False{},
          Equal.cong(Bool, Bool, b => Http.head.folded(t, b), x10,
            at_start(next), Equal.sym(Bool, at_start(next), x10, e5)), r3)),
      Equal.trans(Bool, Next.next.lines(SCon{Chr{x}, t}, cr),
        Next.next.lines(t, x13), True{},
        Equal.cong(Bool, Bool,
          b => Safe.all.step(b, _u => Next.next.lines(t, x13)),
          Bool.or(cr, Bool.not(x10)), True{}, e3),
        Equal.trans(Bool, Next.next.lines(t, x13),
          Next.next.lines(t, after_cr(next)), True{},
          Equal.cong(Bool, Bool, b => Next.next.lines(t, b), x13,
            after_cr(next), Equal.sym(Bool, after_cr(next), x13, e4)), r4))))

# LAW: a pass that reads a head has seen none of them
law plain:
  for s: String
  for +at: Scan.At
  for +p: Scan.Parsed
  for +e: {Some{p} == Scan.finish(Scan.walk(s, at)) : Maybe<&2, Scan.Parsed>}
  Plain(at, s)

def plain(s, at, p, e):
  match s:
    case SNil{}:
      plain.end(at, p, e)
    case SCon{Chr{+x}, +t}:
      +next = Scan.step(at, x)
      plain.step(at, x, t, fine(at, x, going(next, p, t, e)),
        plain(t, next, p, e))
