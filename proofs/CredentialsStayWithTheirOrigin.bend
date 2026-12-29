# proofs of laws/CredentialsStayWithTheirOrigin.bend
import Base
import ../src/http.bend as Http
import ../src/redirect.bend as Redirect
import ../src/url.bend as Url
import ../laws/CredentialsStayWithTheirOrigin.bend as Laws
import ../laws/defs/Credentials.bend as Cred
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/CookieStrings.bend as Str
import ./lemmas/EqualMeansOne.bend as One

# --- which headers go ---

law strip_step:
  for out: Bool
  for h: Http.Header
  for +a: List<&2, Http.Header>
  for +b: List<&2, Http.Header>
  for e: {a == b : List<&2, Http.Header>}
  {Redirect.redirect.strip.step(out, h, a) == Cred.without.step(out, h, b)
    : List<&2, Http.Header>}

def strip_step(out, h, a, b, e):
  match out:
    case True{}:
      e
    case False{}:
      Equal.cong(List<&2, Http.Header>, List<&2, Http.Header>, t => h <> t, a,
        b, e)

law strip_is:
  for hs: List<&2, Http.Header>
  {Redirect.redirect.strip(hs) == Cred.without(hs) : List<&2, Http.Header>}

def strip_is(hs):
  match hs:
    case []:
      {==}
    case Http.H{+name, value} <> +t:
      strip_step(Cred.credential(name), Http.H{name, value},
        Redirect.redirect.strip(t), Cred.without(t), strip_is(t))

def Laws.other_origin(url, next, hs, e):
  %e : {Redirect.redirect.headers.of(_, hs) == Cred.without(hs)
    : List<&2, Http.Header>}
  strip_is(hs)

def Laws.same_origin(url, next, hs, e):
  %e : {Redirect.redirect.headers.of(_, hs) == hs : List<&2, Http.Header>}
  {==}

# --- none of them is found afterwards ---

# a kept header is not the one looked for
law kept_misses:
  for +low: String
  for +want: String
  for value: String
  for +rest: String
  for hit: Bool
  for +eh: {hit == String.eq(low, want) : Bool}
  for ek: {False{} == Cred.credential.of(low) : Bool}
  for ew: {True{} == Cred.credential.of(want) : Bool}
  {Http.headers.find.pick(value, hit, _u => rest) == rest : String}

def kept_misses(low, want, value, rest, hit, eh, ek, ew):
  match hit:
    case False{}:
      {==}
    case True{}:
      M1.eq.bit.absurd(&2, {value == rest : String},
        Equal.trans(Bool, False{}, Cred.credential.of(low), True{}, ek,
          Equal.trans(Bool, Cred.credential.of(low), Cred.credential.of(want),
            True{},
            Equal.cong(String, Bool, x => Cred.credential.of(x), low, want,
              One.string_eq_true(low, want,
                Equal.sym(Bool, True{}, String.eq(low, want), eh))),
            Equal.sym(Bool, True{}, Cred.credential.of(want), ew))))

law none_step:
  for +name: String
  for value: String
  for +t: List<&2, Http.Header>
  for +want: String
  for out: Bool
  for eo: {out == Cred.credential(name) : Bool}
  for ew: {True{} == Cred.credential.of(want) : Bool}
  for +ih: {Http.headers.find.go(Cred.without(t), want) == "" : String}
  {Http.headers.find.go(Cred.without.step(out, Http.H{name, value},
    Cred.without(t)), want) == "" : String}

def none_step(name, value, t, want, out, eo, ew, ih):
  match out:
    case True{}:
      ih
    case False{}:
      +low = String.to_lower(name)
      +rest = Http.headers.find.go(Cred.without(t), want)
      Equal.trans(String, Http.headers.find.pick(value, String.eq(low, want),
        _u => rest), rest, "",
        kept_misses(low, want, value, rest, String.eq(low, want), {==}, eo, ew),
        ih)

law none_go:
  for hs: List<&2, Http.Header>
  for +want: String
  for +ew: {True{} == Cred.credential.of(want) : Bool}
  {Http.headers.find.go(Cred.without(hs), want) == "" : String}

def none_go(hs, want, ew):
  match hs:
    case []:
      {==}
    case Http.H{+name, value} <> +t:
      none_step(name, value, t, want, Cred.credential(name), {==}, ew,
        none_go(t, want, ew))

def Laws.none_found(hs, name, e):
  none_go(hs, String.to_lower(name), e)

# --- what one origin is ---

law and_false:
  for a: Bool
  {Bool.and(a, False{}) == False{} : Bool}

def and_false(a):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

def Laws.same_parts(scheme, host, port, _path1, _path2):
  +low = String.to_lower(host)
  +su = Redirect.redirect.secured(scheme, port, scheme, port)
  %Equal.sym(Bool, String.eq(low, low), True{}, Str.eq_self(low))
    : {Bool.and(_, Bool.or(Bool.and(String.eq(scheme, scheme),
      U32.is_eq(port, port)), su)) == True{} : Bool}
  %Equal.sym(Bool, String.eq(scheme, scheme), True{}, Str.eq_self(scheme))
    : {Bool.or(Bool.and(_, U32.is_eq(port, port)), su) == True{} : Bool}
  %Equal.sym(Cmp, U32.cmp(port, port), EQ{}, M1.eq.u32_cmp_self(port))
    : {Bool.or(Cmp.is_eq(_), su) == True{} : Bool}
  {==}

def Laws.other_host(scheme1, host1, port1, _path1, scheme2, host2, port2, _path2, e):
  %e : {Bool.and(_, Bool.or(Bool.and(String.eq(scheme1, scheme2),
    U32.is_eq(port1, port2)), Redirect.redirect.secured(scheme1, port1,
    scheme2, port2))) == False{} : Bool}
  {==}

def Laws.other_port(scheme1, host1, port1, _path1, scheme2, host2, port2, _path2, e, eu):
  +hosts = String.eq(String.to_lower(host1), String.to_lower(host2))
  +schemes = String.eq(scheme1, scheme2)
  %eu : {Bool.and(hosts, Bool.or(Bool.and(schemes, U32.is_eq(port1, port2)),
    _)) == False{} : Bool}
  %e : {Bool.and(hosts, Bool.or(Bool.and(schemes, _), False{})) == False{}
    : Bool}
  %Equal.sym(Bool, Bool.and(schemes, False{}), False{}, and_false(schemes))
    : {Bool.and(hosts, Bool.or(_, False{})) == False{} : Bool}
  and_false(hosts)

def Laws.other_scheme(scheme1, host1, port1, _path1, scheme2, host2, port2, _path2, e, eu):
  +hosts = String.eq(String.to_lower(host1), String.to_lower(host2))
  %eu : {Bool.and(hosts, Bool.or(Bool.and(String.eq(scheme1, scheme2),
    U32.is_eq(port1, port2)), _)) == False{} : Bool}
  %e : {Bool.and(hosts, Bool.or(Bool.and(_, U32.is_eq(port1, port2)),
    False{})) == False{} : Bool}
  and_false(hosts)
