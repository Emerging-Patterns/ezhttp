# For every Max-Age text and age in seconds: a Max-Age that reads as n
# seconds keeps the cookie alive exactly while its age is below n (so
# Max-Age=0 is never alive and Max-Age=1 is alive at 0 s, not at 1 s), one
# below zero never does (so Max-Age=-1 deletes a cookie as Max-Age=0 does),
# and a Max-Age that is no number (absent, a session cookie, or junk) leaves
# it alive (RFC 6265 §5.2.2, §5.3 step 3). Which texts read as what:
# laws/CookieMaxAgeIgnoresJunk.bend.
import Base
import ../src/cookie.bend as Cookie

# LAW (RFC 6265 §5.2.2): alive while the age is below Max-Age
law cookie_alive_max_age:
  for max_age: String
  for +n: Nat
  for +age: Nat
  for e: {Cookie.Lasts{n} == Cookie.cookie.age.read(max_age) : Cookie.Age}
  {Cookie.cookie.alive(max_age, age) == Nat.is_lt(age, n) : Bool}

# LAW (§5.2.2): a Max-Age below zero is the earliest time there is, expired
# at every age
law cookie_alive_below:
  for max_age: String
  for +age: Nat
  for e: {Cookie.Expired{} == Cookie.cookie.age.read(max_age) : Cookie.Age}
  {Cookie.cookie.alive(max_age, age) == False{} : Bool}

# LAW (§5.3 step 3): no Max-Age, a session cookie, alive
law cookie_alive_session:
  for max_age: String
  for +age: Nat
  for e: {Cookie.NoAge{} == Cookie.cookie.age.read(max_age) : Cookie.Age}
  {Cookie.cookie.alive(max_age, age) == True{} : Bool}
