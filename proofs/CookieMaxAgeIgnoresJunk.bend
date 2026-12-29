# proofs of laws/CookieMaxAgeIgnoresJunk.bend
import Base
import ../src/http.bend as Http
import ../src/cookie.bend as Cookie
import ../laws/CookieMaxAgeIgnoresJunk.bend as Laws
import ../laws/defs/Decimal.bend as D
import ./lemmas/BaseEqualities.bend as M1

def Laws.cookie_named_max_age(_c, _value):
  {==}

def Laws.cookie_age_junk(_c, _raw):
  {==}

def Laws.cookie_age_digits(_c, _raw, _n):
  {==}

def Laws.cookie_age_below(_c, _raw):
  {==}

# --- which values are numbers ---

# digits read with what came before them
law digits_all:
  for s: String
  for +so_far: Bool
  {Cookie.cookie.digits(s, so_far) == Bool.and(so_far, D.all(s)) : Bool}

def digits_all(s, so_far):
  match s so_far:
    case SNil{} True{}:
      {==}
    case SNil{} False{}:
      {==}
    case SCon{h, t} True{}:
      digits_all(t, U32.is_lt(Http.digits.val(h), 10))
    case SCon{h, t} False{}:
      digits_all(t, False{})

def Laws.age_minus(h, t, e):
  %Equal.trans(Bool, True{}, D.all(SCon{h, t}),
    Cookie.cookie.digits(SCon{h, t}, True{}), e,
    Equal.sym(Bool, Cookie.cookie.digits(SCon{h, t}, True{}),
      D.all(SCon{h, t}), digits_all(SCon{h, t}, True{})))
    : {Cookie.cookie.age.below(_) == Cookie.Expired{} : Cookie.Age}
  {==}

def Laws.age_minus_junk(t, e):
  match t:
    case SNil{}:
      M1.eq.bit.absurd(&2, {Cookie.cookie.age.read("-") == Cookie.NoAge{}
        : Cookie.Age}, e)
    case SCon{+h, +u}:
      %Equal.trans(Bool, False{}, D.all(SCon{h, u}),
        Cookie.cookie.digits(SCon{h, u}, True{}), e,
        Equal.sym(Bool, Cookie.cookie.digits(SCon{h, u}, True{}),
          D.all(SCon{h, u}), digits_all(SCon{h, u}, True{})))
        : {Cookie.cookie.age.below(_) == Cookie.NoAge{} : Cookie.Age}
      {==}

def Laws.age_minus_alone(t, e):
  match t:
    case SNil{}:
      {==}
    case SCon{+h, +u}:
      M1.eq.bit.absurd(&2, {Cookie.cookie.age.read(SCon{'-', SCon{h, u}})
        == Cookie.NoAge{} : Cookie.Age}, Equal.sym(Bool, True{}, False{}, e))

def Laws.age_empty(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +u}:
      M1.eq.bit.absurd(&2, {Cookie.cookie.age.read(SCon{h, u})
        == Cookie.NoAge{} : Cookie.Age}, Equal.sym(Bool, True{}, False{}, e))

def Laws.age_seconds(h, t, n, e1, e2):
  %e1 : {Cookie.cookie.age.signed(_, h, t) == Cookie.Lasts{n} : Cookie.Age}
  %e2 : {Cookie.cookie.age.of(_) == Cookie.Lasts{n} : Cookie.Age}
  {==}

def Laws.age_other(h, t, e1, e2):
  %e1 : {Cookie.cookie.age.signed(_, h, t) == Cookie.NoAge{} : Cookie.Age}
  %e2 : {Cookie.cookie.age.of(_) == Cookie.NoAge{} : Cookie.Age}
  {==}
