# the characters of a name told by their codes are those written out
# (laws/RequestNamesItsHost.bend): the codes under 128 one by one, and no code
# with a bit over those is in the text
import Base
import ../../src/http.bend as Http
import ../../src/url.bend as Url
import ./BaseEqualities.bend as M
import ./EqualMeansOne.bend as One

# whether every bit of a word is unset
def unset(n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      match w:
        case WCon{b, +t}:
          Bool.and(Bool.not(b), unset(p, t))

law unset_is_zero:
  for n: Nat
  for w: Word(n)
  for e: {unset(n, w) == True{} : Bool}
  {w == Word.zero(n) : Word(n)}

def unset_is_zero(n, w, e):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              M.eq.bit.absurd(&2, {WCon{True{}, t} == Word.zero(1n+p)
                : Word(1n+p)}, e)
            case False{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, t,
                Word.zero(p), unset_is_zero(p, t, e))

# a comparison of one bit with an unset one, over a tail that did not compare LT
law bit_not_lt:
  for b: Bool
  for c: Cmp
  for e: {Cmp.is_lt(c) == False{} : Bool}
  {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == False{} : Bool}

def bit_not_lt(b, c, e):
  match b c:
    case _ LT{}:
      M.eq.bit.absurd(&2, {Cmp.is_lt(Word.cmp.fin(b, False{}, LT{})) == False{}
        : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case False{} EQ{}:
      {==}
    case True{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case True{} GT{}:
      {==}

law set_bit_gt:
  for c: Cmp
  for e: {Cmp.is_lt(c) == False{} : Bool}
  {Word.cmp.fin(True{}, False{}, c) == GT{} : Cmp}

def set_bit_gt(c, e):
  match c:
    case LT{}:
      M.eq.bit.absurd(&2, {Word.cmp.fin(True{}, False{}, LT{}) == GT{} : Cmp},
        Equal.sym(Bool, True{}, False{}, e))
    case EQ{}:
      {==}
    case GT{}:
      {==}

# no word is less than zero
law never_under:
  for n: Nat
  for w: Word(n)
  {Cmp.is_lt(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}

def never_under(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{b, +t}:
          bit_not_lt(b, Word.cmp(p, t, Word.zero(p)), never_under(p, t))

# a word with a bit set is over zero
law set_is_over:
  for n: Nat
  for w: Word(n)
  for e: {unset(n, w) == False{} : Bool}
  {Word.cmp(n, w, Word.zero(n)) == GT{} : Cmp}

def set_is_over(n, w, e):
  match n:
    case 0n:
      match w:
        case WNil{}:
          M.eq.bit.absurd(&2, {Word.cmp(0n, WNil{}, Word.zero(0n)) == GT{}
            : Cmp}, Equal.sym(Bool, True{}, False{}, e))
    case 1n++p:
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              %Equal.sym(Cmp, Word.cmp(p, t, Word.zero(p)), GT{},
                set_is_over(p, t, e))
                : {Word.cmp.fin(False{}, False{}, _) == GT{} : Cmp}
              {==}
            case True{}:
              set_bit_gt(Word.cmp(p, t, Word.zero(p)), never_under(p, t))

# the word of a code with these seven bits and nothing over them
def small(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool) -> Char:
  Chr{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3,
        WCon{b4, WCon{b5, WCon{b6, Word.zero(25n)}}}}}}}}}

# the 128 codes under 128, each told as the text is walked
law under:
  for b0: Bool
  for b1: Bool
  for b2: Bool
  for b3: Bool
  for b4: Bool
  for b5: Bool
  for b6: Bool
  {Http.host.plain.has(small(b0, b1, b2, b3, b4, b5, b6))
    == Url.holds(Http.host.plain(), small(b0, b1, b2, b3, b4, b5, b6)) : Bool}

def under(b0, b1, b2, b3, b4, b5, b6):
  match b0 b1 b2 b3 b4 b5 b6:
    case False{} False{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} True{}:
      {==}

# whether every character of a text is one told by its code
def all_has(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{h, t}:
      Bool.and(Http.host.plain.has(h), all_has(t))

law or_true:
  for a: Bool
  {Bool.or(a, True{}) == True{} : Bool}

def or_true(a):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

# a text's character is told when all of them are: by whether it is the first,
# or as said of the rest
law held.at:
  for +h: Char
  for +t: String
  for +c: Char
  for eh: {Http.host.plain.has(h) == True{} : Bool}
  for ih: {Bool.or(Http.host.plain.has(c), Bool.not(Url.holds(t, c)))
    == True{} : Bool}
  for b: Bool
  for eb: {Char.is_eq(h, c) == b : Bool}
  {Bool.or(Http.host.plain.has(c), Bool.not(Bool.or(b, Url.holds(t, c))))
    == True{} : Bool}

def held.at(h, t, c, eh, ih, b, eb):
  match b:
    case True{}:
      %One.char_eq_true(h, c, eb)
        : {Bool.or(Http.host.plain.has(_), False{}) == True{} : Bool}
      %Equal.sym(Bool, Http.host.plain.has(h), True{}, eh)
        : {Bool.or(_, False{}) == True{} : Bool}
      {==}
    case False{}:
      ih

law held:
  for s: String
  for +c: Char
  for +ea: {all_has(s) == True{} : Bool}
  {Bool.or(Http.host.plain.has(c), Bool.not(Url.holds(s, c))) == True{} : Bool}

def held(s, c, ea):
  match s:
    case SNil{}:
      or_true(Http.host.plain.has(c))
    case SCon{+h, +t}:
      held.at(h, t, c,
        M.eq.and.left(Http.host.plain.has(h), all_has(t), ea),
        held(t, c, M.eq.and.right(Http.host.plain.has(h), all_has(t), ea)),
        Char.is_eq(h, c), {==})

# a code told as none is not in the text
law outside:
  for +c: Char
  for +e: {Http.host.plain.has(c) == False{} : Bool}
  {Url.holds(Http.host.plain(), c) == False{} : Bool}

def outside(c, e):
  M.eq.not.true(Url.holds(Http.host.plain(), c),
    Equal.trans(Bool, Bool.not(Url.holds(Http.host.plain(), c)),
      Bool.or(Http.host.plain.has(c),
        Bool.not(Url.holds(Http.host.plain(), c))), True{},
      Equal.cong(Bool, Bool,
        x => Bool.or(x, Bool.not(Url.holds(Http.host.plain(), c))), False{},
        Http.host.plain.has(c),
        Equal.sym(Bool, Http.host.plain.has(c), False{}, e)),
      held(Http.host.plain(), c, {==})))

# the bits of a word over its lowest seven
def over(w: Word(32n)) -> Word(25n):
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, r}}}}}}}:
      r

# a code with a bit over the seventh is told as none: it compares over 126
law high:
  for w: Word(32n)
  for +e: {unset(25n, over(w)) == False{} : Bool}
  {Http.host.plain.has(Chr{U32{w}}) == False{} : Bool}

def high(w, e):
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5,
            WCon{b6, +r}}}}}}}:
      %Equal.sym(Cmp, Word.cmp(25n, r, Word.zero(25n)), GT{},
        set_is_over(25n, r, e))
        : {Bool.and(Cmp.is_le(Word.cmp.fin(b0, False{},
          Word.cmp.fin(b1, True{},
          Word.cmp.fin(b2, True{},
          Word.cmp.fin(b3, True{},
          Word.cmp.fin(b4, True{},
          Word.cmp.fin(b5, True{},
          Word.cmp.fin(b6, True{},
          _)))))))), Http.host.plain.of(U32{WCon{b0, WCon{b1,
          WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, r}}}}}}}})) == False{} : Bool}
      {==}

# a character told by its code is one in the text, by whether a bit is set over
# the seventh
law by_top:
  for z: Bool
  for w: Word(32n)
  for +e: {unset(25n, over(w)) == z : Bool}
  {Http.host.plain.has(Chr{U32{w}})
    == Url.holds(Http.host.plain(), Chr{U32{w}}) : Bool}

def by_top(z, w, e):
  match z w:
    case True{} WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5,
            WCon{b6, +r}}}}}}}:
      %Equal.sym(Word(25n), r, Word.zero(25n), unset_is_zero(25n, r, e))
        : {Http.host.plain.has(Chr{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3,
          WCon{b4, WCon{b5, WCon{b6, _}}}}}}}}})
          == Url.holds(Http.host.plain(), Chr{U32{WCon{b0, WCon{b1, WCon{b2,
          WCon{b3, WCon{b4, WCon{b5, WCon{b6, _}}}}}}}}}) : Bool}
      under(b0, b1, b2, b3, b4, b5, b6)
    case False{} +v:
      Equal.trans(Bool, Http.host.plain.has(Chr{U32{v}}), False{},
        Url.holds(Http.host.plain(), Chr{U32{v}}), high(v, e),
        Equal.sym(Bool, Url.holds(Http.host.plain(), Chr{U32{v}}), False{},
          outside(Chr{U32{v}}, high(v, e))))

law has_is:
  for c: Char
  {Http.host.plain.has(c) == Url.holds(Http.host.plain(), c) : Bool}

def has_is(c):
  match c:
    case Chr{x}:
      match x:
        case U32{+w}:
          by_top(unset(25n, over(w)), w, {==})
