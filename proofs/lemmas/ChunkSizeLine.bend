# what the machine makes of a size line's characters is what the text of the
# line says: the size trimmed out from before its `;`, accepted as hex.well
# accepts it and read as hexlen reads it
import Base
import ../../src/http.bend as Http
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./NatOrder.bend as M3
import ./NumberOrder.bend as Num
import ./EqualMeansOne.bend as One
import ./ChunkChars.bend as Ch
import ./ChunkLineRun.bend as Run

# --- the text of the token ---

def before_semi.on(semi: Bool, c: Char, rest: Unit -> String) -> String:
  match semi:
    case True{}:
      ""
    case False{}:
      SCon{c, rest(Unit{})}

# the characters before the first `;`
def before_semi(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{+c, t}:
      before_semi.on(Char.is_eq(c, ';'), c, _u => before_semi(t))

def trimr.on(drop: Bool, c: Char, rest: String) -> String:
  match drop:
    case True{}:
      ""
    case False{}:
      SCon{c, rest}

# a text without the blanks at its end
def trimr(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{+c, t}:
      +r = trimr(t)
      trimr.on(Bool.and(Char.is_space(c), String.is_empty(r)), c, r)

# --- Base's trim_end is that ---

law append_nil:
  for a: String
  {a ++ "" == a : String}

def append_nil(a):
  match a:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      Equal.cong(String, String, x => SCon{c, x}, t ++ "", t, append_nil(t))

law append_assoc:
  for a: String
  for +b: String
  for +c: String
  {(a ++ b) ++ c == a ++ (b ++ c) : String}

def append_assoc(a, b, c):
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, x => SCon{h, x}, (t ++ b) ++ c,
        t ++ (b ++ c), append_assoc(t, b, c))

law rev_go:
  for s: String
  for +acc: String
  {String.reverse.go(s, acc) == String.reverse.go(s, "") ++ acc : String}

def rev_go(s, acc):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(String, String.reverse.go(t, SCon{h, acc}),
        String.reverse.go(t, "") ++ SCon{h, acc},
        String.reverse.go(t, SCon{h, ""}) ++ acc,
        rev_go(t, SCon{h, acc}),
        Equal.sym(String, String.reverse.go(t, SCon{h, ""}) ++ acc,
          String.reverse.go(t, "") ++ SCon{h, acc},
          Equal.trans(String, String.reverse.go(t, SCon{h, ""}) ++ acc,
            (String.reverse.go(t, "") ++ SCon{h, ""}) ++ acc,
            String.reverse.go(t, "") ++ SCon{h, acc},
            Equal.cong(String, String, x => x ++ acc,
              String.reverse.go(t, SCon{h, ""}),
              String.reverse.go(t, "") ++ SCon{h, ""},
              rev_go(t, SCon{h, ""})),
            append_assoc(String.reverse.go(t, ""), SCon{h, ""}, acc))))

# the trim of the front of the reversed text, then a last character
def front.on(empty: Bool, +a: String, +h: Char, space: Bool) -> String:
  match empty:
    case True{}:
      Bool.pick(String, space, "", SCon{h, ""})
    case False{}:
      a ++ SCon{h, ""}

law start_snoc:
  for a: String
  for +h: Char
  {String.trim_start(a ++ SCon{h, ""})
    == front.on(String.is_empty(String.trim_start(a)), String.trim_start(a), h,
      Char.is_space(h)) : String}

law start_one:
  for +h: Char
  for space: Bool
  {String.trim_start.if("", h, space)
    == Bool.pick(String, space, "", SCon{h, ""}) : String}

def start_one(_h, space):
  match space:
    case False{}:
      {==}
    case True{}:
      {==}

law start_snoc.on:
  for +t: String
  for +c: Char
  for +h: Char
  for space: Bool
  for ih: {String.trim_start(t ++ SCon{h, ""})
    == front.on(String.is_empty(String.trim_start(t)), String.trim_start(t), h,
      Char.is_space(h)) : String}
  {String.trim_start.if(t ++ SCon{h, ""}, c, space)
    == front.on(String.is_empty(String.trim_start.if(t, c, space)),
      String.trim_start.if(t, c, space), h, Char.is_space(h)) : String}

def start_snoc.on(t, c, h, space, ih):
  match space:
    case False{}:
      {==}
    case True{}:
      ih

def start_snoc(a, h):
  match a:
    case SNil{}:
      start_one(h, Char.is_space(h))
    case SCon{+c, +t}:
      start_snoc.on(t, c, h, Char.is_space(c), start_snoc(t, h))

# the reverse of a text is empty as the text is
law rev_empty:
  for a: String
  {String.is_empty(String.reverse(a)) == String.is_empty(a) : Bool}

law go_empty:
  for t: String
  for +h: Char
  for +acc: String
  {String.is_empty(String.reverse.go(t, SCon{h, acc})) == False{} : Bool}

def go_empty(t, h, acc):
  match t:
    case SNil{}:
      {==}
    case SCon{+c, +r}:
      go_empty(r, c, SCon{h, acc})

def rev_empty(a):
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      go_empty(t, h, "")

law rev_snoc:
  for a: String
  for +h: Char
  {String.reverse(a ++ SCon{h, ""}) == SCon{h, String.reverse(a)} : String}

law go_snoc:
  for a: String
  for +h: Char
  for +acc: String
  {String.reverse.go(a ++ SCon{h, ""}, acc)
    == SCon{h, String.reverse.go(a, acc)} : String}

def go_snoc(a, h, acc):
  match a:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      go_snoc(t, h, SCon{c, acc})

def rev_snoc(a, h):
  go_snoc(a, h, "")

law end_cons.on:
  for +a: String
  for +h: Char
  for empty: Bool
  for +space: Bool
  for +ee: {empty == String.is_empty(String.reverse(a)) : Bool}
  {String.reverse(front.on(empty, a, h, space))
    == trimr.on(Bool.and(space, empty), h, String.reverse(a)) : String}

law is_nil:
  for s: String
  for e: {True{} == String.is_empty(s) : Bool}
  {s == "" : String}

def is_nil(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      M1.eq.bit.absurd(&2, {SCon{h, t} == "" : String},
        Equal.sym(Bool, True{}, False{}, e))

law one.on:
  for +h: Char
  for space: Bool
  {String.reverse(Bool.pick(String, space, "", SCon{h, ""}))
    == trimr.on(Bool.and(space, True{}), h, "") : String}

def one.on(_h, space):
  match space:
    case False{}:
      {==}
    case True{}:
      {==}

law and_no:
  for b: Bool
  {Bool.and(b, False{}) == False{} : Bool}

def and_no(b):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def end_cons.on(a, h, empty, space, ee):
  match empty:
    case True{}:
      %Equal.sym(String, String.reverse(a), "",
        is_nil(String.reverse(a), ee))
        : {String.reverse(Bool.pick(String, space, "", SCon{h, ""}))
          == trimr.on(Bool.and(space, True{}), h, _) : String}
      one.on(h, space)
    case False{}:
      %Equal.sym(Bool, Bool.and(space, False{}), False{}, and_no(space))
        : {String.reverse(a ++ SCon{h, ""})
          == trimr.on(_, h, String.reverse(a)) : String}
      rev_snoc(a, h)

law trim_end:
  for s: String
  {String.trim_end(s) == trimr(s) : String}

def trim_end(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      +a = String.trim_start(String.reverse(t))
      +space = Char.is_space(h)
      %Equal.sym(String, String.reverse.go(t, SCon{h, ""}),
        String.reverse(t) ++ SCon{h, ""}, rev_go(t, SCon{h, ""}))
        : {String.reverse(String.trim_start(_)) == trimr(SCon{h, t}) : String}
      %Equal.sym(String, String.trim_start(String.reverse(t) ++ SCon{h, ""}),
        front.on(String.is_empty(a), a, h, space),
        start_snoc(String.reverse(t), h))
        : {String.reverse(_) == trimr(SCon{h, t}) : String}
      %trim_end(t)
        : {String.reverse(front.on(String.is_empty(a), a, h, space))
          == trimr.on(Bool.and(space, String.is_empty(_)), h, _) : String}
      %Equal.sym(Bool, String.is_empty(String.reverse(a)), String.is_empty(a),
        rev_empty(a))
        : {String.reverse(front.on(String.is_empty(a), a, h, space))
          == trimr.on(Bool.and(space, _), h, String.reverse(a)) : String}
      end_cons.on(a, h, String.is_empty(a), space,
        Equal.sym(Bool, String.is_empty(String.reverse(a)),
          String.is_empty(a), rev_empty(a)))

# --- the token is the trimmed text before the `;` ---

law first_push:
  for c: Char
  for ps: List<&2, String>
  {Http.first(String.split.push(c, ps)) == SCon{c, Http.first(ps)} : String}

def first_push(_c, ps):
  match ps:
    case []:
      {==}
    case h <> t:
      {==}

law first_fin:
  for c: Char
  for +ps: List<&2, String>
  for +rest: String
  for semi: Bool
  for e: {Http.first(ps) == rest : String}
  {Http.first(String.split.fin(c, ps, semi))
    == before_semi.on(semi, c, _u => rest) : String}

def first_fin(c, ps, rest, semi, e):
  match semi:
    case True{}:
      {==}
    case False{}:
      Equal.trans(String, Http.first(String.split.push(c, ps)),
        SCon{c, Http.first(ps)}, SCon{c, rest}, first_push(c, ps),
        Equal.cong(String, String, x => SCon{c, x}, Http.first(ps), rest, e))

law first_split:
  for s: String
  {Http.first(String.split(s, ';')) == before_semi(s) : String}

def first_split(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      first_fin(c, String.split(t, ';'), before_semi(t), Char.is_eq(c, ';'),
        first_split(t))

# --- what a character is ---

type Class is Data:
  ChBlank{}
  ChSemi{}
  ChZero{}
  ChDigit{}
  ChOther{}

def class.zero(zero: Bool, digit: Bool) -> Class:
  match zero digit:
    case True{} _:
      ChZero{}
    case False{} True{}:
      ChDigit{}
    case False{} False{}:
      ChOther{}

def class.of(space: Bool, semi: Bool, zero: Bool, digit: Bool) -> Class:
  match space semi:
    case True{} _:
      ChBlank{}
    case False{} True{}:
      ChSemi{}
    case False{} False{}:
      class.zero(zero, digit)

# a character's class
def class(+c: Char) -> Class:
  class.of(Char.is_space(c), Char.is_eq(c, ';'), Char.is_eq(c, '0'),
    Http.hex.digit(c))

# what a class says of its character
def Is(+c: Char, k: Class) -> Type:
  match k:
    case ChBlank{}:
      {Char.is_space(c) == True{} : Bool} & {Char.is_eq(c, ';') == False{}
        : Bool} & {Http.hex.digit(c) == False{} : Bool}
    case ChSemi{}:
      {Char.is_space(c) == False{} : Bool} & {Char.is_eq(c, ';') == True{}
        : Bool} & {Http.hex.digit(c) == False{} : Bool}
    case ChZero{}:
      {Char.is_space(c) == False{} : Bool} & {Char.is_eq(c, ';') == False{}
        : Bool} & {Http.hex.digit(c) == True{} : Bool} & {Char.is_eq(c, '0')
        == True{} : Bool} & {Http.hex.val(c) == 0 : U32}
    case ChDigit{}:
      {Char.is_space(c) == False{} : Bool} & {Char.is_eq(c, ';') == False{}
        : Bool} & {Http.hex.digit(c) == True{} : Bool} & {Char.is_eq(c, '0')
        == False{} : Bool}
    case ChOther{}:
      {Char.is_space(c) == False{} : Bool} & {Char.is_eq(c, ';') == False{}
        : Bool} & {Http.hex.digit(c) == False{} : Bool}

law says.blank:
  for +c: Char
  for semi: Bool
  for es: {Char.is_eq(c, ';') == semi : Bool}
  for +e: {Char.is_space(c) == True{} : Bool}
  Is(c, ChBlank{})

def says.blank(c, semi, es, e):
  match semi:
    case False{}:
      (e, es, Ch.blank_hex(c, e))
    case True{}:
      M1.eq.bit.absurd(&1, Is(c, ChBlank{}), Equal.trans(Bool, False{},
        Char.is_space(c), True{}, Equal.sym(Bool, Char.is_space(c), False{},
          Ch.semi_blank(c, es)), e))

law says.semi:
  for +c: Char
  for +e: {Char.is_eq(c, ';') == True{} : Bool}
  Is(c, ChSemi{})

def says.semi(c, e):
  (Ch.semi_blank(c, e), e, Ch.semi_hex(c, e))

law says.zero:
  for +c: Char
  for zero: Bool
  for digit: Bool
  for es: {Char.is_space(c) == False{} : Bool}
  for em: {Char.is_eq(c, ';') == False{} : Bool}
  for ez: {Char.is_eq(c, '0') == zero : Bool}
  for ed: {Http.hex.digit(c) == digit : Bool}
  Is(c, class.zero(zero, digit))

def says.zero(c, zero, digit, es, em, ez, ed):
  match zero digit:
    case True{} _:
      +z = ez
      (es, em, Ch.zero_hex(c, z), z, Ch.zero_val(c, z))
    case False{} True{}:
      (es, em, ed, ez)
    case False{} False{}:
      (es, em, ed)

law says.of:
  for +c: Char
  for space: Bool
  for +es: {Char.is_space(c) == space : Bool}
  for semi: Bool
  for +em: {Char.is_eq(c, ';') == semi : Bool}
  Is(c, class.of(space, semi, Char.is_eq(c, '0'), Http.hex.digit(c)))

def says.of(c, space, es, semi, em):
  match space semi:
    case True{} _:
      says.blank(c, Char.is_eq(c, ';'), {==}, es)
    case False{} True{}:
      says.semi(c, em)
    case False{} False{}:
      says.zero(c, Char.is_eq(c, '0'), Http.hex.digit(c), es, em, {==}, {==})

# LAW: a character is what its class says
law says:
  for +c: Char
  Is(c, class(c))

def says(c):
  says.of(c, Char.is_space(c), {==}, Char.is_eq(c, ';'), {==})

# --- what a character does to a line that is not over ---

law spaced.blank:
  for p: Line.Phase
  for n: Nat
  for d: Nat
  for len: Nat
  for +c: Char
  for o: Bool
  for e: {Char.is_space(c) == True{} : Bool}
  {Line.scan.spaced(Line.scan.blank(c), p, n, d, len, c, o)
    == Run.open(Line.scan.after.blank(p), n, d, len, True{}) : Line.Scan}

def spaced.blank(p, n, d, len, c, o, e):
  %Equal.sym(Bool, Char.is_space(c), True{}, e)
    : {Line.scan.spaced(_, p, n, d, len, c, o)
      == Run.open(Line.scan.after.blank(p), n, d, len, True{}) : Line.Scan}
  {==}

law spaced.semi:
  for p: Line.Phase
  for n: Nat
  for d: Nat
  for len: Nat
  for +c: Char
  for o: Bool
  for es: {Char.is_space(c) == False{} : Bool}
  for e: {Char.is_eq(c, ';') == True{} : Bool}
  {Line.scan.spaced(Line.scan.blank(c), p, n, d, len, c, o)
    == Run.open(Line.scan.after.semi(p), n, d, len, True{}) : Line.Scan}

def spaced.semi(p, n, d, len, c, o, es, e):
  %Equal.sym(Bool, Char.is_space(c), False{}, es)
    : {Line.scan.spaced(_, p, n, d, len, c, o)
      == Run.open(Line.scan.after.semi(p), n, d, len, True{}) : Line.Scan}
  %Equal.sym(Bool, Char.is_eq(c, ';'), True{}, e)
    : {Line.scan.other(_, p, n, d, len, c, o)
      == Run.open(Line.scan.after.semi(p), n, d, len, True{}) : Line.Scan}
  {==}

law spaced.ink:
  for p: Line.Phase
  for n: Nat
  for d: Nat
  for len: Nat
  for +c: Char
  for o: Bool
  for es: {Char.is_space(c) == False{} : Bool}
  for em: {Char.is_eq(c, ';') == False{} : Bool}
  for hex: Bool
  for eh: {Http.hex.digit(c) == hex : Bool}
  for zero: Bool
  for ez: {Char.is_eq(c, '0') == zero : Bool}
  {Line.scan.spaced(Line.scan.blank(c), p, n, d, len, c, o)
    == Line.scan.in(hex, p, n, d, len, Http.hex.val(c), zero, o) : Line.Scan}

def spaced.ink(p, n, d, len, c, o, es, em, hex, eh, zero, ez):
  %Equal.sym(Bool, Char.is_space(c), False{}, es)
    : {Line.scan.spaced(_, p, n, d, len, c, o)
      == Line.scan.in(hex, p, n, d, len, Http.hex.val(c), zero, o) : Line.Scan}
  %Equal.sym(Bool, Char.is_eq(c, ';'), False{}, em)
    : {Line.scan.other(_, p, n, d, len, c, o)
      == Line.scan.in(hex, p, n, d, len, Http.hex.val(c), zero, o) : Line.Scan}
  %eh : {Line.scan.other(False{}, p, n, d, len, c, o)
    == Line.scan.in(_, p, n, d, len, Http.hex.val(c), zero, o) : Line.Scan}
  %ez : {Line.scan.other(False{}, p, n, d, len, c, o)
    == Line.scan.in(Http.hex.digit(c), p, n, d, len, Http.hex.val(c), _, o)
    : Line.Scan}
  {==}

# --- what a character does to the text of the token ---

def tail(s: String) -> String:
  trimr(before_semi(s))

law tail.semi:
  for +c: Char
  for +r: String
  for e: {Char.is_eq(c, ';') == True{} : Bool}
  {tail(SCon{c, r}) == "" : String}

def tail.semi(c, r, e):
  %Equal.sym(Bool, Char.is_eq(c, ';'), True{}, e)
    : {trimr(before_semi.on(_, c, _u => before_semi(r))) == "" : String}
  {==}

law tail.more:
  for +c: Char
  for +r: String
  for em: {Char.is_eq(c, ';') == False{} : Bool}
  for space: Bool
  for es: {Char.is_space(c) == space : Bool}
  {tail(SCon{c, r})
    == trimr.on(Bool.and(space, String.is_empty(tail(r))), c, tail(r)) : String}

def tail.more(c, r, em, space, es):
  %Equal.sym(Bool, Char.is_eq(c, ';'), False{}, em)
    : {trimr(before_semi.on(_, c, _u => before_semi(r)))
      == trimr.on(Bool.and(space, String.is_empty(tail(r))), c, tail(r))
      : String}
  %es : {trimr(SCon{c, before_semi(r)})
    == trimr.on(Bool.and(_, String.is_empty(tail(r))), c, tail(r)) : String}
  {==}

# a blank at the end leaves a text empty when the rest is
law on_empty:
  for empty: Bool
  for c: Char
  for r: String
  for e: {String.is_empty(r) == empty : Bool}
  {String.is_empty(trimr.on(empty, c, r)) == empty : Bool}

def on_empty(empty, c, r, e):
  match empty:
    case True{}:
      {==}
    case False{}:
      {==}

def all(t: String) -> Bool:
  Http.hex.rest(t, True{})

law rest_no:
  for t: String
  {Http.hex.rest(t, False{}) == False{} : Bool}

def rest_no(t):
  match t:
    case SNil{}:
      {==}
    case SCon{_h, _t}:
      {==}

law all.no:
  for c: Char
  for +r: String
  for e: {Http.hex.digit(c) == False{} : Bool}
  {all(SCon{c, r}) == False{} : Bool}

def all.no(c, r, e):
  %Equal.sym(Bool, Http.hex.digit(c), False{}, e)
    : {Http.hex.rest(r, _) == False{} : Bool}
  rest_no(r)

law all.yes:
  for c: Char
  for +r: String
  for e: {Http.hex.digit(c) == True{} : Bool}
  {all(SCon{c, r}) == all(r) : Bool}

def all.yes(c, r, e):
  %Equal.sym(Bool, Http.hex.digit(c), True{}, e)
    : {Http.hex.rest(r, _) == all(r) : Bool}
  {==}

law lt_not_ge.of:
  for c: Cmp
  for e: {Cmp.is_lt(c) == True{} : Bool}
  {Cmp.is_ge(c) == False{} : Bool}

def lt_not_ge.of(c, e):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, e)
    case GT{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool}, e)

law go.hex:
  for c: Char
  for +r: String
  for +n: Nat
  for e: {Http.hex.digit(c) == True{} : Bool}
  {Http.hex.go(SCon{c, r}, n)
    == Http.hex.go(r, Nat.add(Nat.mul(n, 16n), U32.to_nat(Http.hex.val(c))))
    : Nat}

def go.hex(c, r, n, e):
  +d = c
  +v = Http.hex.val(d)
  %Equal.sym(Bool, U32.is_ge(v, 16), False{},
    lt_not_ge.of(U32.cmp(v, 16), e))
    : {Http.hex.step(_, n, _u => Http.hex.go(r,
      Nat.add(Nat.mul(n, 16n), U32.to_nat(v))))
      == Http.hex.go(r, Nat.add(Nat.mul(n, 16n), U32.to_nat(v))) : Nat}
  {==}

# --- the outcome of a line ---

type Got is Data:
  Bad{}
  Ok{n: Nat, odd: Bool}

def sized(good: Bool, n: Nat, odd: Bool) -> Got:
  match good:
    case True{}:
      Ok{n, odd}
    case False{}:
      Bad{}

def outcome(+s: Line.Scan) -> Got:
  sized(Bool.not(Line.scan.sizeless(Run.phase.of(s))), Run.n.of(s),
    Run.odd.of(s))

law ext:
  for s: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  {outcome(Run.chars(s, Run.open(Line.Extension{}, n, d, len, True{})))
    == Ok{n, True{}} : Got}

def ext(s, n, d, len):
  match s:
    case SNil{}:
      {==}
    case SCon{c, r}:
      ext(r, n, d, 1n+len)

law nosize:
  for s: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  {outcome(Run.chars(s, Run.open(Line.NoSize{}, n, d, len, True{})))
    == Bad{} : Got}

def nosize(s, n, d, len):
  match s:
    case SNil{}:
      {==}
    case SCon{c, r}:
      nosize(r, n, d, 1n+len)

# --- after the blanks that follow a size ---

law after:
  for s: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  {outcome(Run.chars(s, Run.open(Line.After{}, n, d, len, True{})))
    == sized(String.is_empty(tail(s)), n, True{}) : Got}

law after.step:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for k: Class
  for f: Is(c, k)
  for +ih: {outcome(Run.chars(r, Run.open(Line.After{}, n, d, 1n+len, True{})))
    == sized(String.is_empty(tail(r)), n, True{}) : Got}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.After{}, n,
      d, 1n+len, c, True{})))
    == sized(String.is_empty(tail(SCon{c, r})), n, True{}) : Got}

# a hex digit or not, after those blanks
law after.gone:
  for +r: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +c: Char
  for hex: Bool
  {outcome(Run.chars(r, Line.scan.in(hex, Line.After{}, n, d, 1n+len,
    Http.hex.val(c), Char.is_eq(c, '0'), True{}))) == Bad{} : Got}

def after.gone(r, n, d, len, _c, hex):
  match hex:
    case True{}:
      nosize(r, n, d, 1n+len)
    case False{}:
      nosize(r, n, d, 1n+len)

# a character that is no blank and no `;` after them: no size
law after.ink:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +hex: Bool
  for +eh: {Http.hex.digit(c) == hex : Bool}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.After{}, n,
      d, 1n+len, c, True{})))
    == sized(String.is_empty(tail(SCon{c, r})), n, True{}) : Got}

def after.ink(c, r, n, d, len, es, em, hex, eh):
  %Equal.sym(String, tail(SCon{c, r}), SCon{c, tail(r)},
    tail.more(c, r, em, False{}, es))
    : {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.After{},
      n, d, 1n+len, c, True{}))) == sized(String.is_empty(_), n, True{}) : Got}
  %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.After{}, n,
    d, 1n+len, c, True{}),
    Line.scan.in(hex, Line.After{}, n, d, 1n+len, Http.hex.val(c),
      Char.is_eq(c, '0'), True{}),
    spaced.ink(Line.After{}, n, d, 1n+len, c, True{}, es, em, hex, eh,
      Char.is_eq(c, '0'), {==}))
    : {outcome(Run.chars(r, _)) == Bad{} : Got}
  after.gone(r, n, d, len, c, hex)

def after.step(c, r, n, d, len, k, f, ih):
  match k:
    case ChBlank{}:
      (+es, +em, _ed) = f
      +es2 = es
      %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.After{},
        n, d, 1n+len, c, True{}),
        Run.open(Line.After{}, n, d, 1n+len, True{}),
        spaced.blank(Line.After{}, n, d, 1n+len, c, True{}, es2))
        : {outcome(Run.chars(r, _))
          == sized(String.is_empty(tail(SCon{c, r})), n, True{}) : Got}
      %Equal.sym(String, tail(SCon{c, r}), trimr.on(String.is_empty(tail(r)),
        c, tail(r)), tail.more(c, r, em, True{}, es2))
        : {outcome(Run.chars(r, Run.open(Line.After{}, n, d, 1n+len, True{})))
          == sized(String.is_empty(_), n, True{}) : Got}
      %Equal.sym(Bool, String.is_empty(trimr.on(String.is_empty(tail(r)), c,
        tail(r))), String.is_empty(tail(r)),
        on_empty(String.is_empty(tail(r)), c, tail(r), {==}))
        : {outcome(Run.chars(r, Run.open(Line.After{}, n, d, 1n+len, True{})))
          == sized(_, n, True{}) : Got}
      ih
    case ChSemi{}:
      (+es, +em, _ed) = f
      %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.After{},
        n, d, 1n+len, c, True{}),
        Run.open(Line.Extension{}, n, d, 1n+len, True{}),
        spaced.semi(Line.After{}, n, d, 1n+len, c, True{}, es, em))
        : {outcome(Run.chars(r, _))
          == sized(String.is_empty(tail(SCon{c, r})), n, True{}) : Got}
      %Equal.sym(String, tail(SCon{c, r}), "", tail.semi(c, r, em))
        : {outcome(Run.chars(r, Run.open(Line.Extension{}, n, d, 1n+len,
          True{}))) == sized(String.is_empty(_), n, True{}) : Got}
      ext(r, n, d, 1n+len)
    case ChZero{}:
      (+es, +em, ed, _ez, _v) = f
      after.ink(c, r, n, d, len, es, em, True{}, ed)
    case ChDigit{}:
      (+es, +em, ed, _ez) = f
      after.ink(c, r, n, d, len, es, em, True{}, ed)
    case ChOther{}:
      (+es, +em, ed) = f
      after.ink(c, r, n, d, len, es, em, False{}, ed)

def after(s, n, d, len):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +r}:
      after.step(c, r, n, d, len, class(c), says(c), after(r, n, d, 1n+len))

# --- the digits of a size ---

# whether a token after `d` digits is digits, not too many
def fits(+t: String, d: Nat) -> Bool:
  Bool.and(all(t), Nat.is_le(Nat.add(d, String.length(t)), 11n))

# what a line that ends where it stands says, or `tail` and a blank before
law stop:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +o: Bool
  for el: {Nat.is_le(d, 11n) == True{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +es: {Char.is_space(c) == True{} : Bool}
  for +eh: {Http.hex.digit(c) == False{} : Bool}
  for empty: Bool
  for +ee: {String.is_empty(tail(r)) == empty : Bool}
  {sized(empty, n, True{})
    == sized(fits(tail(SCon{c, r}), d), Http.hex.go(tail(SCon{c, r}), n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

law or_false:
  for b: Bool
  {Bool.or(b, False{}) == b : Bool}

def or_false(b):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# no characters of a token are few enough, and worth what was there
law none:
  for +n: Nat
  for +d: Nat
  for +o: Bool
  for el: {Nat.is_le(d, 11n) == True{} : Bool}
  {sized(True{}, n, o) == sized(fits("", d), n, o) : Got}

def none(n, d, o, el):
  %Equal.sym(Nat, Nat.add(d, 0n), d, M3.add_zero(d))
    : {sized(True{}, n, o) == sized(Nat.is_le(_, 11n), n, o) : Got}
  %Equal.sym(Bool, Nat.is_le(d, 11n), True{}, el)
    : {sized(True{}, n, o) == sized(_, n, o) : Got}
  {==}

law stop.of:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for el: {Nat.is_le(d, 11n) == True{} : Bool}
  for +eh: {Http.hex.digit(c) == False{} : Bool}
  for empty: Bool
  {sized(empty, n, True{})
    == sized(fits(trimr.on(empty, c, tail(r)), d),
      Http.hex.go(trimr.on(empty, c, tail(r)), n), True{}) : Got}

def stop.of(c, r, n, d, el, eh, empty):
  match empty:
    case True{}:
      none(n, d, True{}, el)
    case False{}:
      %Equal.sym(Bool, all(SCon{c, tail(r)}), False{},
        all.no(c, tail(r), eh))
        : {sized(False{}, n, True{}) == sized(Bool.and(_,
          Nat.is_le(Nat.add(d, String.length(SCon{c, tail(r)})), 11n)),
          Http.hex.go(SCon{c, tail(r)}, n), True{}) : Got}
      {==}

def stop(c, r, n, d, o, el, em, es, eh, empty, ee):
  %Equal.sym(String, tail(SCon{c, r}),
    trimr.on(String.is_empty(tail(r)), c, tail(r)),
    tail.more(c, r, em, True{}, es))
    : {sized(empty, n, True{}) == sized(fits(_, d), Http.hex.go(_, n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
  %Equal.sym(Bool, all(SCon{c, r}), False{}, all.no(c, r, eh))
    : {sized(empty, n, True{})
      == sized(fits(trimr.on(String.is_empty(tail(r)), c, tail(r)), d),
        Http.hex.go(trimr.on(String.is_empty(tail(r)), c, tail(r)), n),
        Bool.or(o, Bool.not(_))) : Got}
  %Equal.sym(Bool, Bool.or(o, True{}), True{}, Run.or_true(o))
    : {sized(empty, n, True{})
      == sized(fits(trimr.on(String.is_empty(tail(r)), c, tail(r)), d),
        Http.hex.go(trimr.on(String.is_empty(tail(r)), c, tail(r)), n), _)
      : Got}
  %Equal.sym(Bool, String.is_empty(tail(r)), empty, ee)
    : {sized(empty, n, True{})
      == sized(fits(trimr.on(_, c, tail(r)), d),
        Http.hex.go(trimr.on(_, c, tail(r)), n), True{}) : Got}
  stop.of(c, r, n, d, el, eh, empty)

law lt_le:
  for d: Nat
  for m: Nat
  for e: {Nat.is_lt(d, m) == True{} : Bool}
  {Nat.is_le(1n+d, m) == True{} : Bool}

def lt_le(d, m, e):
  match d m:
    case 0n 0n:
      M1.eq.bit.absurd(&2, {Nat.is_le(1n, 0n) == True{} : Bool}, e)
    case 0n 1n+q:
      Num.le_zero(q)
    case 1n+p 0n:
      M1.eq.bit.absurd(&2, {Nat.is_le(2n+p, 0n) == True{} : Bool}, e)
    case 1n+p 1n+q:
      lt_le(p, q, e)

law full:
  for d: Nat
  for m: Nat
  for +k: Nat
  for e: {Nat.is_lt(d, m) == False{} : Bool}
  {Nat.is_le(Nat.add(d, 1n+k), m) == False{} : Bool}

def full(d, m, k, e):
  match d m:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      M1.eq.bit.absurd(&2, {Nat.is_le(1n+k, 1n+q) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      full(p, q, k, e)

law digits:
  for s: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +el: {Nat.is_le(d, 11n) == True{} : Bool}
  {outcome(Run.chars(s, Run.open(Line.Digits{}, n, d, len, o)))
    == sized(fits(tail(s), d), Http.hex.go(tail(s), n),
      Bool.or(o, Bool.not(all(s)))) : Got}

# what the text says of a token that goes on with a digit
law digits.rhs:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +o: Bool
  for +eh: {Http.hex.digit(c) == True{} : Bool}
  {sized(Bool.and(all(tail(r)), Nat.is_le(Nat.add(d,
      1n+String.length(tail(r))), 11n)),
      Http.hex.go(tail(r), Nat.add(Nat.mul(n, 16n),
        U32.to_nat(Http.hex.val(c)))), Bool.or(o, Bool.not(all(r))))
    == sized(fits(SCon{c, tail(r)}, d), Http.hex.go(SCon{c, tail(r)}, n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def digits.rhs(c, r, n, d, o, eh):
  +v = Nat.add(Nat.mul(n, 16n), U32.to_nat(Http.hex.val(c)))
  %Equal.sym(Bool, all(SCon{c, r}), all(r), all.yes(c, r, eh))
    : {sized(Bool.and(all(tail(r)), Nat.is_le(Nat.add(d,
      1n+String.length(tail(r))), 11n)), Http.hex.go(tail(r), v),
      Bool.or(o, Bool.not(all(r))))
      == sized(fits(SCon{c, tail(r)}, d), Http.hex.go(SCon{c, tail(r)}, n),
        Bool.or(o, Bool.not(_))) : Got}
  %Equal.sym(Nat, Http.hex.go(SCon{c, tail(r)}, n), Http.hex.go(tail(r), v),
    go.hex(c, tail(r), n, eh))
    : {sized(Bool.and(all(tail(r)), Nat.is_le(Nat.add(d,
      1n+String.length(tail(r))), 11n)), Http.hex.go(tail(r), v),
      Bool.or(o, Bool.not(all(r))))
      == sized(fits(SCon{c, tail(r)}, d), _, Bool.or(o, Bool.not(all(r))))
      : Got}
  %Equal.sym(Bool, all(SCon{c, tail(r)}), all(tail(r)),
    all.yes(c, tail(r), eh))
    : {sized(Bool.and(all(tail(r)), Nat.is_le(Nat.add(d,
      1n+String.length(tail(r))), 11n)), Http.hex.go(tail(r), v),
      Bool.or(o, Bool.not(all(r))))
      == sized(Bool.and(_, Nat.is_le(Nat.add(d, 1n+String.length(tail(r))),
        11n)), Http.hex.go(tail(r), v), Bool.or(o, Bool.not(all(r)))) : Got}
  {==}

law digits.more:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for more: Bool
  for +el: {Nat.is_lt(d, 11n) == more : Bool}
  for ih: @+n: Nat -> @+d: Nat ->
    @+el: {Nat.is_le(d, 11n) == True{} : Bool} ->
    {outcome(Run.chars(r, Run.open(Line.Digits{}, n, d, 1n+len, o)))
      == sized(fits(tail(r), d), Http.hex.go(tail(r), n),
        Bool.or(o, Bool.not(all(r)))) : Got}
  {outcome(Run.chars(r, Line.scan.digit(more, n, d, 1n+len, Http.hex.val(c),
      o)))
    == sized(Bool.and(all(tail(r)), Nat.is_le(Nat.add(d,
      1n+String.length(tail(r))), 11n)),
      Http.hex.go(tail(r), Nat.add(Nat.mul(n, 16n),
        U32.to_nat(Http.hex.val(c)))), Bool.or(o, Bool.not(all(r)))) : Got}

def digits.more(c, r, n, d, len, o, more, el, ih):
  match more:
    case True{}:
      +v = Nat.add(Nat.mul(n, 16n), U32.to_nat(Http.hex.val(c)))
      %Equal.sym(Nat, Nat.add(d, 1n+String.length(tail(r))),
        1n+Nat.add(d, String.length(tail(r))),
        M3.add_succ(d, String.length(tail(r))))
        : {outcome(Run.chars(r, Run.open(Line.Digits{}, v, 1n+d, 1n+len, o)))
          == sized(Bool.and(all(tail(r)), Nat.is_le(_, 11n)),
            Http.hex.go(tail(r), v), Bool.or(o, Bool.not(all(r)))) : Got}
      ih(v, 1n+d, lt_le(d, 11n, el))
    case False{}:
      +v = Nat.add(Nat.mul(n, 16n), U32.to_nat(Http.hex.val(c)))
      %Equal.sym(Bool, Nat.is_le(Nat.add(d, 1n+String.length(tail(r))), 11n),
        False{}, full(d, 11n, String.length(tail(r)), el))
        : {outcome(Run.chars(r, Run.open(Line.NoSize{}, n, d, 1n+len,
          True{}))) == sized(Bool.and(all(tail(r)), _),
            Http.hex.go(tail(r), v), Bool.or(o, Bool.not(all(r)))) : Got}
      %Equal.sym(Bool, Bool.and(all(tail(r)), False{}), False{},
        and_no(all(tail(r))))
        : {outcome(Run.chars(r, Run.open(Line.NoSize{}, n, d, 1n+len,
          True{}))) == sized(_, Http.hex.go(tail(r), v),
            Bool.or(o, Bool.not(all(r)))) : Got}
      nosize(r, n, d, 1n+len)

# a digit of the size, when it may have one more and when it may not
law digits.hex:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +eh: {Http.hex.digit(c) == True{} : Bool}
  for more: Bool
  for +el: {Nat.is_lt(d, 11n) == more : Bool}
  for ih: @+n: Nat -> @+d: Nat ->
    @+el: {Nat.is_le(d, 11n) == True{} : Bool} ->
    {outcome(Run.chars(r, Run.open(Line.Digits{}, n, d, 1n+len, o)))
      == sized(fits(tail(r), d), Http.hex.go(tail(r), n),
        Bool.or(o, Bool.not(all(r)))) : Got}
  {outcome(Run.chars(r, Line.scan.digit(more, n, d, 1n+len, Http.hex.val(c),
      o)))
    == sized(fits(SCon{c, tail(r)}, d), Http.hex.go(SCon{c, tail(r)}, n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def digits.hex(c, r, n, d, len, o, es, em, eh, more, el, ih):
  +v = Nat.add(Nat.mul(n, 16n), U32.to_nat(Http.hex.val(c)))
  +t = tail(r)
  Equal.trans(Got,
    outcome(Run.chars(r, Line.scan.digit(more, n, d, 1n+len,
      Http.hex.val(c), o))),
    sized(Bool.and(all(t), Nat.is_le(Nat.add(d, 1n+String.length(t)), 11n)),
      Http.hex.go(t, v), Bool.or(o, Bool.not(all(r)))),
    sized(fits(SCon{c, t}, d), Http.hex.go(SCon{c, t}, n),
      Bool.or(o, Bool.not(all(SCon{c, r})))),
    digits.more(c, r, n, d, len, o, more, el, ih),
    digits.rhs(c, r, n, d, o, eh))

# a character that is no blank, no `;` and no digit
law other:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +good: Bool
  for +v: Nat
  for +o: Bool
  for e: {good == False{} : Bool}
  {outcome(Run.chars(r, Run.open(Line.NoSize{}, n, d, len, True{})))
    == sized(good, v, o) : Got}

def other(c, r, n, d, len, good, v, o, e):
  %Equal.sym(Bool, good, False{}, e)
    : {outcome(Run.chars(r, Run.open(Line.NoSize{}, n, d, len, True{})))
      == sized(_, v, o) : Got}
  nosize(r, n, d, len)

law digits.step:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +el: {Nat.is_le(d, 11n) == True{} : Bool}
  for k: Class
  for f: Is(c, k)
  for ih: @+n: Nat -> @+d: Nat ->
    @+el: {Nat.is_le(d, 11n) == True{} : Bool} ->
    {outcome(Run.chars(r, Run.open(Line.Digits{}, n, d, 1n+len, o)))
      == sized(fits(tail(r), d), Http.hex.go(tail(r), n),
        Bool.or(o, Bool.not(all(r)))) : Got}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Digits{}, n,
      d, 1n+len, c, o)))
    == sized(fits(tail(SCon{c, r}), d), Http.hex.go(tail(SCon{c, r}), n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

law digits.ink:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +el: {Nat.is_le(d, 11n) == True{} : Bool}
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +hex: Bool
  for +eh: {Http.hex.digit(c) == hex : Bool}
  for ih: @+n: Nat -> @+d: Nat ->
    @+el: {Nat.is_le(d, 11n) == True{} : Bool} ->
    {outcome(Run.chars(r, Run.open(Line.Digits{}, n, d, 1n+len, o)))
      == sized(fits(tail(r), d), Http.hex.go(tail(r), n),
        Bool.or(o, Bool.not(all(r)))) : Got}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Digits{}, n,
      d, 1n+len, c, o)))
    == sized(fits(tail(SCon{c, r}), d), Http.hex.go(tail(SCon{c, r}), n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

law digits.in:
  for +c: Char
  for +r: String
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for hex: Bool
  for +eh: {Http.hex.digit(c) == hex : Bool}
  for ih: @+n: Nat -> @+d: Nat ->
    @+el: {Nat.is_le(d, 11n) == True{} : Bool} ->
    {outcome(Run.chars(r, Run.open(Line.Digits{}, n, d, 1n+len, o)))
      == sized(fits(tail(r), d), Http.hex.go(tail(r), n),
        Bool.or(o, Bool.not(all(r)))) : Got}
  {outcome(Run.chars(r, Line.scan.in(hex, Line.Digits{}, n, d, 1n+len,
      Http.hex.val(c), Char.is_eq(c, '0'), o)))
    == sized(fits(SCon{c, tail(r)}, d), Http.hex.go(SCon{c, tail(r)}, n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def digits.in(c, r, n, d, len, o, es, em, hex, eh, ih):
  match hex:
    case True{}:
      digits.hex(c, r, n, d, len, o, es, em, eh, Nat.is_lt(d, 11n), {==}, ih)
    case False{}:
      other(c, r, n, d, 1n+len, fits(SCon{c, tail(r)}, d),
        Http.hex.go(SCon{c, tail(r)}, n), Bool.or(o, Bool.not(all(SCon{c, r}))),
        Equal.cong(Bool, Bool, x => Bool.and(x,
          Nat.is_le(Nat.add(d, String.length(SCon{c, tail(r)})), 11n)),
          all(SCon{c, tail(r)}), False{}, all.no(c, tail(r), eh)))

def digits.ink(c, r, n, d, len, o, el, es, em, hex, eh, ih):
  %Equal.sym(String, tail(SCon{c, r}), SCon{c, tail(r)},
    tail.more(c, r, em, False{}, es))
    : {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Digits{},
      n, d, 1n+len, c, o))) == sized(fits(_, d), Http.hex.go(_, n),
        Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
  %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.Digits{}, n,
    d, 1n+len, c, o),
    Line.scan.in(hex, Line.Digits{}, n, d, 1n+len, Http.hex.val(c),
      Char.is_eq(c, '0'), o),
    spaced.ink(Line.Digits{}, n, d, 1n+len, c, o, es, em, hex, eh,
      Char.is_eq(c, '0'), {==}))
    : {outcome(Run.chars(r, _)) == sized(fits(SCon{c, tail(r)}, d),
      Http.hex.go(SCon{c, tail(r)}, n), Bool.or(o, Bool.not(all(SCon{c, r}))))
      : Got}
  digits.in(c, r, n, d, len, o, es, em, hex, eh, ih)

def digits.step(c, r, n, d, len, o, el, k, f, ih):
  match k:
    case ChBlank{}:
      (+es, +em, eh) = f
      %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c),
        Line.Digits{}, n, d, 1n+len, c, o),
        Run.open(Line.After{}, n, d, 1n+len, True{}),
        spaced.blank(Line.Digits{}, n, d, 1n+len, c, o, es))
        : {outcome(Run.chars(r, _)) == sized(fits(tail(SCon{c, r}), d),
          Http.hex.go(tail(SCon{c, r}), n),
          Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
      Equal.trans(Got,
        outcome(Run.chars(r, Run.open(Line.After{}, n, d, 1n+len, True{}))),
        sized(String.is_empty(tail(r)), n, True{}),
        sized(fits(tail(SCon{c, r}), d), Http.hex.go(tail(SCon{c, r}), n),
          Bool.or(o, Bool.not(all(SCon{c, r})))),
        after(r, n, d, 1n+len),
        stop(c, r, n, d, o, el, em, es, eh, String.is_empty(tail(r)), {==}))
    case ChSemi{}:
      (+es, +em, eh) = f
      %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c),
        Line.Digits{}, n, d, 1n+len, c, o),
        Run.open(Line.Extension{}, n, d, 1n+len, True{}),
        spaced.semi(Line.Digits{}, n, d, 1n+len, c, o, es, em))
        : {outcome(Run.chars(r, _)) == sized(fits(tail(SCon{c, r}), d),
          Http.hex.go(tail(SCon{c, r}), n),
          Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
      %Equal.sym(String, tail(SCon{c, r}), "", tail.semi(c, r, em))
        : {outcome(Run.chars(r, Run.open(Line.Extension{}, n, d, 1n+len,
          True{}))) == sized(fits(_, d), Http.hex.go(_, n),
            Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
      %Equal.sym(Bool, all(SCon{c, r}), False{}, all.no(c, r, eh))
        : {outcome(Run.chars(r, Run.open(Line.Extension{}, n, d, 1n+len,
          True{}))) == sized(fits("", d), n, Bool.or(o, Bool.not(_))) : Got}
      %Equal.sym(Bool, Bool.or(o, True{}), True{}, Run.or_true(o))
        : {outcome(Run.chars(r, Run.open(Line.Extension{}, n, d, 1n+len,
          True{}))) == sized(fits("", d), n, _) : Got}
      Equal.trans(Got,
        outcome(Run.chars(r, Run.open(Line.Extension{}, n, d, 1n+len,
          True{}))),
        Ok{n, True{}}, sized(fits("", d), n, True{}),
        ext(r, n, d, 1n+len), none(n, d, True{}, el))
    case ChZero{}:
      (+es, +em, +ed, _ez, _v) = f
      digits.ink(c, r, n, d, len, o, el, es, em, True{}, ed, ih)
    case ChDigit{}:
      (+es, +em, +ed, _ez) = f
      digits.ink(c, r, n, d, len, o, el, es, em, True{}, ed, ih)
    case ChOther{}:
      (+es, +em, ed) = f
      digits.ink(c, r, n, d, len, o, el, es, em, False{}, ed, ih)

def digits(s, n, d, len, o, el):
  match s:
    case SNil{}:
      %Equal.sym(Bool, Bool.or(o, False{}), o, or_false(o))
        : {sized(True{}, n, o) == sized(fits("", d), n, _) : Got}
      none(n, d, o, el)
    case SCon{+c, +r}:
      digits.step(c, r, n, d, len, o, el, class(c), says(c),
        +n2 => +d2 => +e2 => digits(r, n2, d2, 1n+len, o, e2))

# --- the leading zeros ---

# whether a token after its leading zeros is digits, not too many
def zfits(+t: String) -> Bool:
  Bool.and(all(t), Nat.is_le(String.length(Http.zeros.bare(t)), 11n))

law zeros:
  for s: String
  for +len: Nat
  for +o: Bool
  {outcome(Run.chars(s, Run.open(Line.Zeros{}, 0n, 0n, len, o)))
    == sized(zfits(tail(s)), Http.hex.go(tail(s), 0n),
      Bool.or(o, Bool.not(all(s)))) : Got}

law zstop.of:
  for +c: Char
  for +r: String
  for +eh: {Http.hex.digit(c) == False{} : Bool}
  for empty: Bool
  {sized(empty, 0n, True{})
    == sized(zfits(trimr.on(empty, c, tail(r))),
      Http.hex.go(trimr.on(empty, c, tail(r)), 0n), True{}) : Got}

def zstop.of(c, r, eh, empty):
  match empty:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, all(SCon{c, tail(r)}), False{},
        all.no(c, tail(r), eh))
        : {sized(False{}, 0n, True{}) == sized(Bool.and(_,
          Nat.is_le(String.length(Http.zeros.bare(SCon{c, tail(r)})), 11n)),
          Http.hex.go(SCon{c, tail(r)}, 0n), True{}) : Got}
      {==}

law zstop:
  for +c: Char
  for +r: String
  for +o: Bool
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +es: {Char.is_space(c) == True{} : Bool}
  for +eh: {Http.hex.digit(c) == False{} : Bool}
  {sized(String.is_empty(tail(r)), 0n, True{})
    == sized(zfits(tail(SCon{c, r})), Http.hex.go(tail(SCon{c, r}), 0n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def zstop(c, r, o, em, es, eh):
  %Equal.sym(String, tail(SCon{c, r}),
    trimr.on(String.is_empty(tail(r)), c, tail(r)),
    tail.more(c, r, em, True{}, es))
    : {sized(String.is_empty(tail(r)), 0n, True{}) == sized(zfits(_),
      Http.hex.go(_, 0n), Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
  %Equal.sym(Bool, all(SCon{c, r}), False{}, all.no(c, r, eh))
    : {sized(String.is_empty(tail(r)), 0n, True{})
      == sized(zfits(trimr.on(String.is_empty(tail(r)), c, tail(r))),
        Http.hex.go(trimr.on(String.is_empty(tail(r)), c, tail(r)), 0n),
        Bool.or(o, Bool.not(_))) : Got}
  %Equal.sym(Bool, Bool.or(o, True{}), True{}, Run.or_true(o))
    : {sized(String.is_empty(tail(r)), 0n, True{})
      == sized(zfits(trimr.on(String.is_empty(tail(r)), c, tail(r))),
        Http.hex.go(trimr.on(String.is_empty(tail(r)), c, tail(r)), 0n), _)
      : Got}
  zstop.of(c, r, eh, String.is_empty(tail(r)))

# another zero: not one of the digits counted, and worth nothing
law zeros.rhs:
  for +c: Char
  for +r: String
  for +o: Bool
  for +eh: {Http.hex.digit(c) == True{} : Bool}
  for +ez: {Char.is_eq(c, '0') == True{} : Bool}
  for +ev: {Http.hex.val(c) == 0 : U32}
  {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n), Bool.or(o, Bool.not(all(r))))
    == sized(zfits(SCon{c, tail(r)}), Http.hex.go(SCon{c, tail(r)}, 0n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def zeros.rhs(c, r, o, eh, ez, ev):
  %Equal.sym(Bool, all(SCon{c, r}), all(r), all.yes(c, r, eh))
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == sized(zfits(SCon{c, tail(r)}), Http.hex.go(SCon{c, tail(r)}, 0n),
        Bool.or(o, Bool.not(_))) : Got}
  %Equal.sym(Nat, Http.hex.go(SCon{c, tail(r)}, 0n),
    Http.hex.go(tail(r), Nat.add(Nat.mul(0n, 16n),
      U32.to_nat(Http.hex.val(c)))), go.hex(c, tail(r), 0n, eh))
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == sized(zfits(SCon{c, tail(r)}), _, Bool.or(o, Bool.not(all(r))))
      : Got}
  %Equal.sym(U32, Http.hex.val(c), 0, ev)
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == sized(zfits(SCon{c, tail(r)}),
        Http.hex.go(tail(r), U32.to_nat(_)), Bool.or(o, Bool.not(all(r))))
      : Got}
  %Equal.sym(Bool, all(SCon{c, tail(r)}), all(tail(r)),
    all.yes(c, tail(r), eh))
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == sized(Bool.and(_,
        Nat.is_le(String.length(Http.zeros.bare(SCon{c, tail(r)})), 11n)),
        Http.hex.go(tail(r), 0n), Bool.or(o, Bool.not(all(r)))) : Got}
  %Equal.sym(Bool, Char.is_eq(c, '0'), True{}, ez)
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == sized(Bool.and(all(tail(r)), Nat.is_le(String.length(
        Http.zeros.bare.at(_, c, tail(r), _u => Http.zeros.bare(tail(r)))),
        11n)), Http.hex.go(tail(r), 0n), Bool.or(o, Bool.not(all(r)))) : Got}
  {==}

# the first digit that counts
law first.rhs:
  for +c: Char
  for +r: String
  for +o: Bool
  for +eh: {Http.hex.digit(c) == True{} : Bool}
  for +ez: {Char.is_eq(c, '0') == False{} : Bool}
  {sized(fits(tail(r), 1n), Http.hex.go(tail(r), U32.to_nat(Http.hex.val(c))),
      Bool.or(o, Bool.not(all(r))))
    == sized(zfits(SCon{c, tail(r)}), Http.hex.go(SCon{c, tail(r)}, 0n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def first.rhs(c, r, o, eh, ez):
  %Equal.sym(Bool, all(SCon{c, r}), all(r), all.yes(c, r, eh))
    : {sized(fits(tail(r), 1n), Http.hex.go(tail(r),
      U32.to_nat(Http.hex.val(c))), Bool.or(o, Bool.not(all(r))))
      == sized(zfits(SCon{c, tail(r)}), Http.hex.go(SCon{c, tail(r)}, 0n),
        Bool.or(o, Bool.not(_))) : Got}
  %Equal.sym(Nat, Http.hex.go(SCon{c, tail(r)}, 0n),
    Http.hex.go(tail(r), U32.to_nat(Http.hex.val(c))),
    go.hex(c, tail(r), 0n, eh))
    : {sized(fits(tail(r), 1n), Http.hex.go(tail(r),
      U32.to_nat(Http.hex.val(c))), Bool.or(o, Bool.not(all(r))))
      == sized(zfits(SCon{c, tail(r)}), _, Bool.or(o, Bool.not(all(r))))
      : Got}
  %Equal.sym(Bool, all(SCon{c, tail(r)}), all(tail(r)),
    all.yes(c, tail(r), eh))
    : {sized(fits(tail(r), 1n), Http.hex.go(tail(r),
      U32.to_nat(Http.hex.val(c))), Bool.or(o, Bool.not(all(r))))
      == sized(Bool.and(_,
        Nat.is_le(String.length(Http.zeros.bare(SCon{c, tail(r)})), 11n)),
        Http.hex.go(tail(r), U32.to_nat(Http.hex.val(c))),
        Bool.or(o, Bool.not(all(r)))) : Got}
  %Equal.sym(Bool, Char.is_eq(c, '0'), False{}, ez)
    : {sized(fits(tail(r), 1n), Http.hex.go(tail(r),
      U32.to_nat(Http.hex.val(c))), Bool.or(o, Bool.not(all(r))))
      == sized(Bool.and(all(tail(r)), Nat.is_le(String.length(
        Http.zeros.bare.at(_, c, tail(r), _u => Http.zeros.bare(tail(r)))),
        11n)), Http.hex.go(tail(r), U32.to_nat(Http.hex.val(c))),
        Bool.or(o, Bool.not(all(r)))) : Got}
  {==}

law zeros.step:
  for +c: Char
  for +r: String
  for +len: Nat
  for +o: Bool
  for k: Class
  for f: Is(c, k)
  for ih: @+len: Nat ->
    {outcome(Run.chars(r, Run.open(Line.Zeros{}, 0n, 0n, len, o)))
      == sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
        Bool.or(o, Bool.not(all(r)))) : Got}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Zeros{}, 0n,
      0n, 1n+len, c, o)))
    == sized(zfits(tail(SCon{c, r})), Http.hex.go(tail(SCon{c, r}), 0n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

# a character in the token, after the leading zeros so far
law zeros.ink:
  for +c: Char
  for +r: String
  for +len: Nat
  for +o: Bool
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +hex: Bool
  for +eh: {Http.hex.digit(c) == hex : Bool}
  for +zero: Bool
  for +ez: {Char.is_eq(c, '0') == zero : Bool}
  for goal: {outcome(Run.chars(r, Line.scan.in(hex, Line.Zeros{}, 0n, 0n,
      1n+len, Http.hex.val(c), zero, o)))
    == sized(zfits(SCon{c, tail(r)}), Http.hex.go(SCon{c, tail(r)}, 0n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Zeros{}, 0n,
      0n, 1n+len, c, o)))
    == sized(zfits(tail(SCon{c, r})), Http.hex.go(tail(SCon{c, r}), 0n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def zeros.ink(c, r, len, o, es, em, hex, eh, zero, ez, goal):
  %Equal.sym(String, tail(SCon{c, r}), SCon{c, tail(r)},
    tail.more(c, r, em, False{}, es))
    : {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Zeros{},
      0n, 0n, 1n+len, c, o))) == sized(zfits(_), Http.hex.go(_, 0n),
        Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
  %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.Zeros{}, 0n,
    0n, 1n+len, c, o),
    Line.scan.in(hex, Line.Zeros{}, 0n, 0n, 1n+len, Http.hex.val(c), zero, o),
    spaced.ink(Line.Zeros{}, 0n, 0n, 1n+len, c, o, es, em, hex, eh, zero, ez))
    : {outcome(Run.chars(r, _)) == sized(zfits(SCon{c, tail(r)}),
      Http.hex.go(SCon{c, tail(r)}, 0n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
  goal

law zeros.digit:
  for +c: Char
  for +r: String
  for +len: Nat
  for +o: Bool
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +ed: {Http.hex.digit(c) == True{} : Bool}
  for +ez: {Char.is_eq(c, '0') == False{} : Bool}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Zeros{}, 0n,
      0n, 1n+len, c, o)))
    == sized(zfits(tail(SCon{c, r})), Http.hex.go(tail(SCon{c, r}), 0n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def zeros.digit(c, r, len, o, es, em, ed, ez):
  +v = U32.to_nat(Http.hex.val(c))
  zeros.ink(c, r, len, o, es, em, True{}, ed, False{}, ez,
    Equal.trans(Got,
      outcome(Run.chars(r, Run.open(Line.Digits{}, v, 1n, 1n+len, o))),
      sized(fits(tail(r), 1n), Http.hex.go(tail(r), v),
        Bool.or(o, Bool.not(all(r)))),
      sized(zfits(SCon{c, tail(r)}), Http.hex.go(SCon{c, tail(r)}, 0n),
        Bool.or(o, Bool.not(all(SCon{c, r})))),
      digits(r, v, 1n, 1n+len, o, {==}), first.rhs(c, r, o, ed, ez)))

law zeros.other:
  for +c: Char
  for +r: String
  for +len: Nat
  for +o: Bool
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +eh: {Http.hex.digit(c) == False{} : Bool}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Zeros{}, 0n,
      0n, 1n+len, c, o)))
    == sized(zfits(tail(SCon{c, r})), Http.hex.go(tail(SCon{c, r}), 0n),
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def zeros.other(c, r, len, o, es, em, eh):
  zeros.ink(c, r, len, o, es, em, False{}, eh, Char.is_eq(c, '0'), {==},
    other(c, r, 0n, 0n, 1n+len, zfits(SCon{c, tail(r)}),
      Http.hex.go(SCon{c, tail(r)}, 0n),
      Bool.or(o, Bool.not(all(SCon{c, r}))),
      Equal.cong(Bool, Bool, x => Bool.and(x, Nat.is_le(
        String.length(Http.zeros.bare(SCon{c, tail(r)})), 11n)),
        all(SCon{c, tail(r)}), False{}, all.no(c, tail(r), eh))))

def zeros.step(c, r, len, o, k, f, ih):
  match k:
    case ChBlank{}:
      (+es, +em, eh) = f
      %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.Zeros{},
        0n, 0n, 1n+len, c, o), Run.open(Line.After{}, 0n, 0n, 1n+len, True{}),
        spaced.blank(Line.Zeros{}, 0n, 0n, 1n+len, c, o, es))
        : {outcome(Run.chars(r, _)) == sized(zfits(tail(SCon{c, r})),
          Http.hex.go(tail(SCon{c, r}), 0n),
          Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
      Equal.trans(Got,
        outcome(Run.chars(r, Run.open(Line.After{}, 0n, 0n, 1n+len, True{}))),
        sized(String.is_empty(tail(r)), 0n, True{}),
        sized(zfits(tail(SCon{c, r})), Http.hex.go(tail(SCon{c, r}), 0n),
          Bool.or(o, Bool.not(all(SCon{c, r})))),
        after(r, 0n, 0n, 1n+len), zstop(c, r, o, em, es, eh))
    case ChSemi{}:
      (+es, +em, eh) = f
      %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.Zeros{},
        0n, 0n, 1n+len, c, o),
        Run.open(Line.Extension{}, 0n, 0n, 1n+len, True{}),
        spaced.semi(Line.Zeros{}, 0n, 0n, 1n+len, c, o, es, em))
        : {outcome(Run.chars(r, _)) == sized(zfits(tail(SCon{c, r})),
          Http.hex.go(tail(SCon{c, r}), 0n),
          Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
      %Equal.sym(String, tail(SCon{c, r}), "", tail.semi(c, r, em))
        : {outcome(Run.chars(r, Run.open(Line.Extension{}, 0n, 0n, 1n+len,
          True{}))) == sized(zfits(_), Http.hex.go(_, 0n),
            Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
      %Equal.sym(Bool, all(SCon{c, r}), False{}, all.no(c, r, eh))
        : {outcome(Run.chars(r, Run.open(Line.Extension{}, 0n, 0n, 1n+len,
          True{}))) == sized(True{}, 0n, Bool.or(o, Bool.not(_))) : Got}
      %Equal.sym(Bool, Bool.or(o, True{}), True{}, Run.or_true(o))
        : {outcome(Run.chars(r, Run.open(Line.Extension{}, 0n, 0n, 1n+len,
          True{}))) == sized(True{}, 0n, _) : Got}
      ext(r, 0n, 0n, 1n+len)
    case ChZero{}:
      (+es, +em, +ed, +ez, ev) = f
      zeros.ink(c, r, len, o, es, em, True{}, ed, True{}, ez,
        Equal.trans(Got,
          outcome(Run.chars(r, Run.open(Line.Zeros{}, 0n, 0n, 1n+len, o))),
          sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
            Bool.or(o, Bool.not(all(r)))),
          sized(zfits(SCon{c, tail(r)}), Http.hex.go(SCon{c, tail(r)}, 0n),
            Bool.or(o, Bool.not(all(SCon{c, r})))),
          ih(1n+len), zeros.rhs(c, r, o, ed, ez, ev)))
    case ChDigit{}:
      (+es, +em, +ed, ez) = f
      zeros.digit(c, r, len, o, es, em, ed, ez)
    case ChOther{}:
      (+es, +em, eh) = f
      zeros.other(c, r, len, o, es, em, eh)

def zeros(s, len, o):
  match s:
    case SNil{}:
      %Equal.sym(Bool, Bool.or(o, False{}), o, or_false(o))
        : {sized(True{}, 0n, o) == sized(True{}, 0n, _) : Got}
      {==}
    case SCon{+c, +r}:
      zeros.step(c, r, len, o, class(c), says(c), +l2 => zeros(r, l2, o))

# --- from the start of the line ---

# the token of a line that may start with blanks
def lead(s: String) -> String:
  trimr(String.trim_start(before_semi(s)))

# what hex.well and hexlen say of a token
def said(+t: String, odd: Bool) -> Got:
  sized(Http.hex.well(t), Http.hex.go(t, 0n), odd)

law whole:
  for s: String
  for +len: Nat
  for +o: Bool
  {outcome(Run.chars(s, Run.open(Line.Lead{}, 0n, 0n, len, o)))
    == said(lead(s), Bool.or(o, Bool.not(all(s)))) : Got}

law lead.blank:
  for +c: Char
  for +r: String
  for +o: Bool
  for +es: {Char.is_space(c) == True{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +eh: {Http.hex.digit(c) == False{} : Bool}
  {said(lead(r), Bool.or(True{}, Bool.not(all(r))))
    == said(lead(SCon{c, r}), Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def lead.blank(c, r, o, es, em, eh):
  %Equal.sym(Bool, all(SCon{c, r}), False{}, all.no(c, r, eh))
    : {said(lead(r), True{}) == said(lead(SCon{c, r}),
      Bool.or(o, Bool.not(_))) : Got}
  %Equal.sym(Bool, Bool.or(o, True{}), True{}, Run.or_true(o))
    : {said(lead(r), True{}) == said(lead(SCon{c, r}), _) : Got}
  %Equal.sym(Bool, Char.is_eq(c, ';'), False{}, em)
    : {said(lead(r), True{}) == said(trimr(String.trim_start(
      before_semi.on(_, c, _u => before_semi(r)))), True{}) : Got}
  %Equal.sym(Bool, Char.is_space(c), True{}, es)
    : {said(lead(r), True{}) == said(trimr(
      String.trim_start.if(before_semi(r), c, _)), True{}) : Got}
  {==}

law lead.ink:
  for +c: Char
  for +r: String
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  {lead(SCon{c, r}) == SCon{c, tail(r)} : String}

def lead.ink(c, r, es, em):
  %Equal.sym(Bool, Char.is_eq(c, ';'), False{}, em)
    : {trimr(String.trim_start(before_semi.on(_, c, _u => before_semi(r))))
      == SCon{c, tail(r)} : String}
  %Equal.sym(Bool, Char.is_space(c), False{}, es)
    : {trimr(String.trim_start.if(before_semi(r), c, _))
      == SCon{c, tail(r)} : String}
  %Equal.sym(Bool, Char.is_space(c), False{}, es)
    : {trimr.on(Bool.and(_, String.is_empty(tail(r))), c, tail(r))
      == SCon{c, tail(r)} : String}
  {==}

law lead.zero:
  for +c: Char
  for +r: String
  for +o: Bool
  for +eh: {Http.hex.digit(c) == True{} : Bool}
  for +ez: {Char.is_eq(c, '0') == True{} : Bool}
  for +ev: {Http.hex.val(c) == 0 : U32}
  {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n), Bool.or(o, Bool.not(all(r))))
    == said(SCon{c, tail(r)}, Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def lead.zero(c, r, o, eh, ez, ev):
  %Equal.sym(Bool, all(SCon{c, r}), all(r), all.yes(c, r, eh))
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == said(SCon{c, tail(r)}, Bool.or(o, Bool.not(_))) : Got}
  %Equal.sym(Nat, Http.hex.go(SCon{c, tail(r)}, 0n),
    Http.hex.go(tail(r), Nat.add(Nat.mul(0n, 16n),
      U32.to_nat(Http.hex.val(c)))), go.hex(c, tail(r), 0n, eh))
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == sized(Http.hex.well(SCon{c, tail(r)}), _,
        Bool.or(o, Bool.not(all(r)))) : Got}
  %Equal.sym(U32, Http.hex.val(c), 0, ev)
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == sized(Http.hex.well(SCon{c, tail(r)}),
        Http.hex.go(tail(r), U32.to_nat(_)), Bool.or(o, Bool.not(all(r))))
      : Got}
  %Equal.sym(Bool, Http.hex.digit(c), True{}, eh)
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == sized(Bool.and(Http.hex.rest(tail(r), _),
        Nat.is_le(String.length(Http.zeros.bare(SCon{c, tail(r)})), 11n)),
        Http.hex.go(tail(r), 0n), Bool.or(o, Bool.not(all(r)))) : Got}
  %Equal.sym(Bool, Char.is_eq(c, '0'), True{}, ez)
    : {sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
      Bool.or(o, Bool.not(all(r))))
      == sized(Bool.and(all(tail(r)), Nat.is_le(String.length(
        Http.zeros.bare.at(_, c, tail(r), _u => Http.zeros.bare(tail(r)))),
        11n)), Http.hex.go(tail(r), 0n), Bool.or(o, Bool.not(all(r)))) : Got}
  {==}

law lead.digit:
  for +c: Char
  for +r: String
  for +o: Bool
  for +eh: {Http.hex.digit(c) == True{} : Bool}
  for +ez: {Char.is_eq(c, '0') == False{} : Bool}
  {sized(fits(tail(r), 1n), Http.hex.go(tail(r), U32.to_nat(Http.hex.val(c))),
      Bool.or(o, Bool.not(all(r))))
    == said(SCon{c, tail(r)}, Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def lead.digit(c, r, o, eh, ez):
  %Equal.sym(Bool, all(SCon{c, r}), all(r), all.yes(c, r, eh))
    : {sized(fits(tail(r), 1n), Http.hex.go(tail(r),
      U32.to_nat(Http.hex.val(c))), Bool.or(o, Bool.not(all(r))))
      == said(SCon{c, tail(r)}, Bool.or(o, Bool.not(_))) : Got}
  %Equal.sym(Nat, Http.hex.go(SCon{c, tail(r)}, 0n),
    Http.hex.go(tail(r), U32.to_nat(Http.hex.val(c))),
    go.hex(c, tail(r), 0n, eh))
    : {sized(fits(tail(r), 1n), Http.hex.go(tail(r),
      U32.to_nat(Http.hex.val(c))), Bool.or(o, Bool.not(all(r))))
      == sized(Http.hex.well(SCon{c, tail(r)}), _,
        Bool.or(o, Bool.not(all(r)))) : Got}
  %Equal.sym(Bool, Http.hex.digit(c), True{}, eh)
    : {sized(fits(tail(r), 1n), Http.hex.go(tail(r),
      U32.to_nat(Http.hex.val(c))), Bool.or(o, Bool.not(all(r))))
      == sized(Bool.and(Http.hex.rest(tail(r), _),
        Nat.is_le(String.length(Http.zeros.bare(SCon{c, tail(r)})), 11n)),
        Http.hex.go(tail(r), U32.to_nat(Http.hex.val(c))),
        Bool.or(o, Bool.not(all(r)))) : Got}
  %Equal.sym(Bool, Char.is_eq(c, '0'), False{}, ez)
    : {sized(fits(tail(r), 1n), Http.hex.go(tail(r),
      U32.to_nat(Http.hex.val(c))), Bool.or(o, Bool.not(all(r))))
      == sized(Bool.and(all(tail(r)), Nat.is_le(String.length(
        Http.zeros.bare.at(_, c, tail(r), _u => Http.zeros.bare(tail(r)))),
        11n)), Http.hex.go(tail(r), U32.to_nat(Http.hex.val(c))),
        Bool.or(o, Bool.not(all(r)))) : Got}
  {==}

# a token that opens with no digit is no size
law lead.none:
  for +c: Char
  for +r: String
  for +eh: {Http.hex.digit(c) == False{} : Bool}
  {Http.hex.well(SCon{c, tail(r)}) == False{} : Bool}

def lead.none(c, r, eh):
  %Equal.sym(Bool, Http.hex.digit(c), False{}, eh)
    : {Bool.and(Http.hex.rest(tail(r), _),
      Nat.is_le(String.length(Http.zeros.bare(SCon{c, tail(r)})), 11n))
      == False{} : Bool}
  %Equal.sym(Bool, Http.hex.rest(tail(r), False{}), False{}, rest_no(tail(r)))
    : {Bool.and(_,
      Nat.is_le(String.length(Http.zeros.bare(SCon{c, tail(r)})), 11n))
      == False{} : Bool}
  {==}

# the first character of a token
law whole.ink:
  for +c: Char
  for +r: String
  for +len: Nat
  for +o: Bool
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +hex: Bool
  for +eh: {Http.hex.digit(c) == hex : Bool}
  for +zero: Bool
  for +ez: {Char.is_eq(c, '0') == zero : Bool}
  for goal: {outcome(Run.chars(r, Line.scan.in(hex, Line.Lead{}, 0n, 0n,
      1n+len, Http.hex.val(c), zero, o)))
    == said(SCon{c, tail(r)}, Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Lead{}, 0n,
      0n, 1n+len, c, o)))
    == said(lead(SCon{c, r}), Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def whole.ink(c, r, len, o, es, em, hex, eh, zero, ez, goal):
  %Equal.sym(String, lead(SCon{c, r}), SCon{c, tail(r)},
    lead.ink(c, r, es, em))
    : {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Lead{},
      0n, 0n, 1n+len, c, o))) == said(_,
        Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
  %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.Lead{}, 0n,
    0n, 1n+len, c, o),
    Line.scan.in(hex, Line.Lead{}, 0n, 0n, 1n+len, Http.hex.val(c), zero, o),
    spaced.ink(Line.Lead{}, 0n, 0n, 1n+len, c, o, es, em, hex, eh, zero, ez))
    : {outcome(Run.chars(r, _)) == said(SCon{c, tail(r)},
      Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
  goal

law whole.zero:
  for +c: Char
  for +r: String
  for +len: Nat
  for +o: Bool
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +ed: {Http.hex.digit(c) == True{} : Bool}
  for +ez: {Char.is_eq(c, '0') == True{} : Bool}
  for +ev: {Http.hex.val(c) == 0 : U32}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Lead{}, 0n,
      0n, 1n+len, c, o)))
    == said(lead(SCon{c, r}), Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def whole.zero(c, r, len, o, es, em, ed, ez, ev):
  whole.ink(c, r, len, o, es, em, True{}, ed, True{}, ez,
    Equal.trans(Got,
      outcome(Run.chars(r, Run.open(Line.Zeros{}, 0n, 0n, 1n+len, o))),
      sized(zfits(tail(r)), Http.hex.go(tail(r), 0n),
        Bool.or(o, Bool.not(all(r)))),
      said(SCon{c, tail(r)}, Bool.or(o, Bool.not(all(SCon{c, r})))),
      zeros(r, 1n+len, o), lead.zero(c, r, o, ed, ez, ev)))

law whole.digit:
  for +c: Char
  for +r: String
  for +len: Nat
  for +o: Bool
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +ed: {Http.hex.digit(c) == True{} : Bool}
  for +ez: {Char.is_eq(c, '0') == False{} : Bool}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Lead{}, 0n,
      0n, 1n+len, c, o)))
    == said(lead(SCon{c, r}), Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def whole.digit(c, r, len, o, es, em, ed, ez):
  +v = U32.to_nat(Http.hex.val(c))
  whole.ink(c, r, len, o, es, em, True{}, ed, False{}, ez,
    Equal.trans(Got,
      outcome(Run.chars(r, Run.open(Line.Digits{}, v, 1n, 1n+len, o))),
      sized(fits(tail(r), 1n), Http.hex.go(tail(r), v),
        Bool.or(o, Bool.not(all(r)))),
      said(SCon{c, tail(r)}, Bool.or(o, Bool.not(all(SCon{c, r})))),
      digits(r, v, 1n, 1n+len, o, {==}), lead.digit(c, r, o, ed, ez)))

law whole.other:
  for +c: Char
  for +r: String
  for +len: Nat
  for +o: Bool
  for +es: {Char.is_space(c) == False{} : Bool}
  for +em: {Char.is_eq(c, ';') == False{} : Bool}
  for +eh: {Http.hex.digit(c) == False{} : Bool}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Lead{}, 0n,
      0n, 1n+len, c, o)))
    == said(lead(SCon{c, r}), Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def whole.other(c, r, len, o, es, em, eh):
  whole.ink(c, r, len, o, es, em, False{}, eh, Char.is_eq(c, '0'), {==},
    other(c, r, 0n, 0n, 1n+len, Http.hex.well(SCon{c, tail(r)}),
      Http.hex.go(SCon{c, tail(r)}, 0n),
      Bool.or(o, Bool.not(all(SCon{c, r}))), lead.none(c, r, eh)))

law whole.step:
  for +c: Char
  for +r: String
  for +len: Nat
  for +o: Bool
  for k: Class
  for f: Is(c, k)
  for ih: @+len: Nat -> @+o: Bool ->
    {outcome(Run.chars(r, Run.open(Line.Lead{}, 0n, 0n, len, o)))
      == said(lead(r), Bool.or(o, Bool.not(all(r)))) : Got}
  {outcome(Run.chars(r, Line.scan.spaced(Line.scan.blank(c), Line.Lead{}, 0n,
      0n, 1n+len, c, o)))
    == said(lead(SCon{c, r}), Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}

def whole.step(c, r, len, o, k, f, ih):
  match k:
    case ChBlank{}:
      (+es, +em, eh) = f
      %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.Lead{},
        0n, 0n, 1n+len, c, o), Run.open(Line.Lead{}, 0n, 0n, 1n+len, True{}),
        spaced.blank(Line.Lead{}, 0n, 0n, 1n+len, c, o, es))
        : {outcome(Run.chars(r, _)) == said(lead(SCon{c, r}),
          Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
      Equal.trans(Got,
        outcome(Run.chars(r, Run.open(Line.Lead{}, 0n, 0n, 1n+len, True{}))),
        said(lead(r), Bool.or(True{}, Bool.not(all(r)))),
        said(lead(SCon{c, r}), Bool.or(o, Bool.not(all(SCon{c, r})))),
        ih(1n+len, True{}), lead.blank(c, r, o, es, em, eh))
    case ChSemi{}:
      (+es, +em, eh) = f
      %Equal.sym(Line.Scan, Line.scan.spaced(Line.scan.blank(c), Line.Lead{},
        0n, 0n, 1n+len, c, o), Run.open(Line.NoSize{}, 0n, 0n, 1n+len, True{}),
        spaced.semi(Line.Lead{}, 0n, 0n, 1n+len, c, o, es, em))
        : {outcome(Run.chars(r, _)) == said(lead(SCon{c, r}),
          Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
      %Equal.sym(Bool, Char.is_eq(c, ';'), True{}, em)
        : {outcome(Run.chars(r, Run.open(Line.NoSize{}, 0n, 0n, 1n+len,
          True{}))) == said(trimr(String.trim_start(before_semi.on(_, c,
            _u => before_semi(r)))),
            Bool.or(o, Bool.not(all(SCon{c, r})))) : Got}
      nosize(r, 0n, 0n, 1n+len)
    case ChZero{}:
      (+es, +em, +ed, +ez, ev) = f
      whole.zero(c, r, len, o, es, em, ed, ez, ev)
    case ChDigit{}:
      (+es, +em, +ed, ez) = f
      whole.digit(c, r, len, o, es, em, ed, ez)
    case ChOther{}:
      (+es, +em, eh) = f
      whole.other(c, r, len, o, es, em, eh)

def whole(s, len, o):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +r}:
      whole.step(c, r, len, o, class(c), says(c),
        +l2 => +o2 => whole(r, l2, o2))
