# For every cookie and Max-Age attribute value (named `max-age` once
# lowercased), a value that is a number, decimal digits with or without a `-`
# before them, replaces the cookie's Max-Age with the value as written, and any
# other value is ignored and the cookie kept as it was (RFC 6265 §5.2.2). A
# number with a `-` says the cookie has expired, whatever its digits; one
# without says how many seconds the cookie lasts
# (laws/CookieAliveUnderMaxAge.bend). A lone `-` is no number, nor are digits
# without a `-` that laws/DecimalsReadUpTo13Digits.bend does not read.
import Base
import ../src/http.bend as Http
import ../src/cookie.bend as Cookie
import ./defs/Decimal.bend as D

# LAW (RFC 6265 §5.2.2): Max-Age is read as a number
law cookie_named_max_age:
  for c: Cookie.Cookie
  for +value: String
  {Cookie.cookie.named(c, "max-age", value)
    == Cookie.cookie.age_ok(c, value, Cookie.cookie.age.read(value))
    : Cookie.Cookie}

# LAW (§5.2.2): a Max-Age that is no number is ignored
law cookie_age_junk:
  for +c: Cookie.Cookie
  for raw: String
  {Cookie.cookie.age_ok(c, raw, Cookie.NoAge{}) == c : Cookie.Cookie}

# LAW (§5.2.2): a Max-Age of seconds is stored as written
law cookie_age_digits:
  for c: Cookie.Cookie
  for raw: String
  for n: Nat
  {Cookie.cookie.age_ok(c, raw, Cookie.Lasts{n}) == Cookie.cookie.age(c, raw)
    : Cookie.Cookie}

# LAW (§5.2.2): a Max-Age below zero is stored as written
law cookie_age_below:
  for c: Cookie.Cookie
  for raw: String
  {Cookie.cookie.age_ok(c, raw, Cookie.Expired{}) == Cookie.cookie.age(c, raw)
    : Cookie.Cookie}

# --- which values are numbers ---

# LAW (§5.2.2): `-` and one or more digits are a number below zero
law age_minus:
  for +h: Char
  for +t: String
  for e: {True{} == D.all(SCon{h, t}) : Bool}
  {Cookie.cookie.age.read(SCon{'-', SCon{h, t}}) == Cookie.Expired{}
    : Cookie.Age}

# LAW (§5.2.2): `-` and anything that is not a digit are no number
law age_minus_junk:
  for +t: String
  for e: {False{} == D.all(t) : Bool}
  {Cookie.cookie.age.read(SCon{'-', t}) == Cookie.NoAge{} : Cookie.Age}

# LAW: a `-` alone is no number
law age_minus_alone:
  for t: String
  for e: {True{} == String.is_empty(t) : Bool}
  {Cookie.cookie.age.read(SCon{'-', t}) == Cookie.NoAge{} : Cookie.Age}

# LAW (§5.2.2): an empty value is no number
law age_empty:
  for s: String
  for e: {True{} == String.is_empty(s) : Bool}
  {Cookie.cookie.age.read(s) == Cookie.NoAge{} : Cookie.Age}

# LAW (§5.2.2): digits are how many seconds the cookie lasts
law age_seconds:
  for +h: Char
  for +t: String
  for +n: Nat
  for e1: {False{} == Char.is_eq(h, '-') : Bool}
  for e2: {Some{n} == Http.digits.read(SCon{h, t}) : Maybe<&2, Nat>}
  {Cookie.cookie.age.read(SCon{h, t}) == Cookie.Lasts{n} : Cookie.Age}

# LAW (§5.2.2): anything else is no number
law age_other:
  for +h: Char
  for +t: String
  for e1: {False{} == Char.is_eq(h, '-') : Bool}
  for e2: {None{} == Http.digits.read(SCon{h, t}) : Maybe<&2, Nat>}
  {Cookie.cookie.age.read(SCon{h, t}) == Cookie.NoAge{} : Cookie.Age}
