# the headers that belong to one origin, and when two URLs share one
import Base
import ../../src/http.bend as Http

# whether a header, by its name, is for the origin it was given for alone
def credential.of(+low: String) -> Bool:
  Bool.or(String.eq(low, "authorization"), Bool.or(String.eq(low, "cookie"),
    Bool.or(String.eq(low, "proxy-authorization"), String.eq(low, "host"))))

# the same, whatever the case of the name
def credential(name: String) -> Bool:
  credential.of(String.to_lower(name))

# a header left out when it is one of those
def without.step(
  out: Bool,
  h: Http.Header,
  rest: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match out:
    case True{}:
      rest
    case False{}:
      h <> rest

# headers without those, the others in order
def without(hs: List<&2, Http.Header>) -> List<&2, Http.Header>:
  match hs:
    case []:
      []
    case Http.H{+name, value} <> t:
      without.step(credential(name), Http.H{name, value}, without(t))

# whether a host is moved from http on port 80 to https on port 443
def secured(s1: String, p1: U32, s2: String, p2: U32) -> Bool:
  Bool.and(Bool.and(String.eq(s1, "http"), U32.is_eq(p1, 80)),
    Bool.and(String.eq(s2, "https"), U32.is_eq(p2, 443)))
