# proofs of laws/UnsafeRequestNotSent.bend
import Base
import ../src/http.bend as Http
import ../src/url.bend as Url
import ../src/body.bend as Body
import ../src/safe.bend as Safe
import ../src/wirespec.bend as Spec
import ../laws/UnsafeRequestNotSent.bend as Laws
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/SafeText.bend as M2

# --- a word and a token ---

# a space or control character anywhere keeps a string from being solid
def solid_refuses(
  a: String,
  +cp: U32,
  +b: String,
  e: {Safe.gap(cp) == True{} : Bool}
) -> {Safe.solid(a ++ SCon{Chr{cp}, b}) == False{} : Bool}:
  match a:
    case SNil{}:
      %Equal.sym(Bool, Safe.gap(cp), True{}, e)
        : {Safe.all.step(Bool.not(_), _u => Safe.solid(b)) == False{} : Bool}
      {==}
    case SCon{Chr{+x}, +t}:
      M2.step_false(Bool.not(Safe.gap(x)), Safe.solid(t ++ SCon{Chr{cp}, b}),
        solid_refuses(t, cp, b, e))

def Laws.word_refuses_gap(a, cp, b, e):
  M2.and_false(Bool.not(String.is_empty(a ++ SCon{Chr{cp}, b})),
    Safe.solid(a ++ SCon{Chr{cp}, b}), solid_refuses(a, cp, b, e))

# what may follow a word's first character is solid
def solid_after(
  t: String,
  w: {Bool.or(String.is_empty(t), Safe.word(t)) == True{} : Bool}
) -> {Safe.solid(t) == True{} : Bool}:
  match t:
    case SNil{}:
      {==}
    case SCon{h, u}:
      w

def Laws.word_passes_other(cp, t, e, w):
  %Equal.sym(Bool, Safe.gap(cp), False{}, e)
    : {Safe.all.step(Bool.not(_), _u => Safe.solid(t)) == True{} : Bool}
  solid_after(t, w)

def Laws.empty_is_neither(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      M1.eq.bit.absurd(&2,
        {Bool.or(Safe.word(SCon{h, t}), Safe.token(SCon{h, t})) == False{}
          : Bool}, e)

# a character no token holds, anywhere, fails the check
def tchars_refuses(
  a: String,
  +cp: U32,
  +b: String,
  e: {Safe.tchar(cp) == False{} : Bool}
) -> {Safe.tchars(a ++ SCon{Chr{cp}, b}) == False{} : Bool}:
  match a:
    case SNil{}:
      %Equal.sym(Bool, Safe.tchar(cp), False{}, e)
        : {Safe.all.step(_, _u => Safe.tchars(b)) == False{} : Bool}
      {==}
    case SCon{Chr{+x}, +t}:
      M2.step_false(Safe.tchar(x), Safe.tchars(t ++ SCon{Chr{cp}, b}),
        tchars_refuses(t, cp, b, e))

def Laws.token_refuses_other(a, cp, b, e):
  M2.and_false(Safe.word(a ++ SCon{Chr{cp}, b}),
    Safe.tchars(a ++ SCon{Chr{cp}, b}), tchars_refuses(a, cp, b, e))

def Laws.token_is_word(s, e):
  M1.eq.and.left(Safe.word(s), Safe.tchars(s), e)

def Laws.token_refuses_colon(a, b):
  Laws.token_refuses_other(a, 58, b, {==})

# --- what is not sent ---

# whether the check found a reason not to send
def stopped(m: Maybe<&2, String>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{why}:
      True{}

# a request with a reason not to be sent is not sent
def refused(
  m: Maybe<&2, String>,
  go: Unit -> Spec.Exchange,
  e: {stopped(m) == True{} : Bool}
) -> {Spec.wire.exchange.method(Spec.wire.plan.of(m, go)) == None{} : Maybe<&2, String>}:
  match m:
    case None{}:
      M1.eq.bit.absurd(&2, {Spec.wire.exchange.method(go(Unit{})) == None{}
        : Maybe<&2, String>}, e)
    case Some{why}:
      {==}

# a part that is not fit stops the request
def stops_here(
  x: Bool,
  why: String,
  r: Maybe<&2, String>,
  e: {x == False{} : Bool}
) -> {stopped(Spec.wire.unfit.or(x, why, _u => r)) == True{} : Bool}:
  %Equal.sym(Bool, x, False{}, e)
    : {stopped(Spec.wire.unfit.or(_, why, _u => r)) == True{} : Bool}
  {==}

# a part whose rest stops the request stops it, fit or not
def stops_later(
  x: Bool,
  why: String,
  r: Maybe<&2, String>,
  e: {stopped(r) == True{} : Bool}
) -> {stopped(Spec.wire.unfit.or(x, why, _u => r)) == True{} : Bool}:
  match x:
    case True{}:
      e
    case False{}:
      {==}

# what is left of the check after the host
def after_host(+path: String, hs: List<&2, Http.Header>) -> Maybe<&2, String>:
  Spec.wire.unfit.or(Safe.word(path), Spec.wire.no.path(),
    _w => Spec.wire.unfit.fields(hs))

# what is left of the check after the method
def after_method(
  +host: String,
  +path: String,
  hs: List<&2, Http.Header>
) -> Maybe<&2, String>:
  Spec.wire.unfit.or(Safe.word(host), Spec.wire.no.host(),
    _v => after_host(path, hs))

# what is left of the check after the scheme
def after_scheme(
  +method: String,
  +host: String,
  +path: String,
  hs: List<&2, Http.Header>
) -> Maybe<&2, String>:
  Spec.wire.unfit.or(Safe.token(method), Spec.wire.no.method(),
    _u => after_method(host, path, hs))

def Laws.plan_refuses_scheme(method, scheme, host, port, path, hs, b, e):
  refused(Spec.wire.unfit(method, scheme, host, path, hs),
    _u => Spec.wire.exchange.body(method, Url.Loc{scheme, host, port, path},
      hs, b),
    stops_here(Url.is_http(scheme), Spec.wire.no.scheme(),
      after_scheme(method, host, path, hs), e))

def Laws.plan_bad_url(_method, _why, _hs, _b):
  {==}

def Laws.plan_refuses_method(method, l, hs, b, e):
  match l:
    case Url.Bad{why}:
      {==}
    case Url.Loc{+scheme, +host, port, +path}:
      refused(Spec.wire.unfit(method, scheme, host, path, hs),
        _u => Spec.wire.exchange.body(method, Url.Loc{scheme, host, port, path},
          hs, b),
        stops_later(Url.is_http(scheme), Spec.wire.no.scheme(), after_scheme(method, host, path, hs),
          stops_here(Safe.token(method), Spec.wire.no.method(),
            after_method(host, path, hs), e)))

def Laws.plan_refuses_host(method, scheme, host, port, path, hs, b, e):
  refused(Spec.wire.unfit(method, scheme, host, path, hs),
    _u => Spec.wire.exchange.body(method, Url.Loc{scheme, host, port, path},
      hs, b),
    stops_later(Url.is_http(scheme), Spec.wire.no.scheme(), after_scheme(method, host, path, hs),
      stops_later(Safe.token(method), Spec.wire.no.method(),
        after_method(host, path, hs),
        stops_here(Safe.word(host), Spec.wire.no.host(), after_host(path, hs),
          e))))

def Laws.plan_refuses_path(method, scheme, host, port, path, hs, b, e):
  refused(Spec.wire.unfit(method, scheme, host, path, hs),
    _u => Spec.wire.exchange.body(method, Url.Loc{scheme, host, port, path},
      hs, b),
    stops_later(Url.is_http(scheme), Spec.wire.no.scheme(), after_scheme(method, host, path, hs),
      stops_later(Safe.token(method), Spec.wire.no.method(),
        after_method(host, path, hs),
        stops_later(Safe.word(host), Spec.wire.no.host(), after_host(path, hs),
          stops_here(Safe.word(path), Spec.wire.no.path(),
            Spec.wire.unfit.fields(hs), e)))))

# two parts that are not both fit stop the request
def stops_pair(
  x: Bool,
  y: Bool,
  w1: String,
  w2: String,
  r: Maybe<&2, String>,
  e: {Bool.and(x, y) == False{} : Bool}
) -> {stopped(Spec.wire.unfit.or(x, w1, _u => Spec.wire.unfit.or(y, w2, _v => r))) == True{} : Bool}:
  match x:
    case True{}:
      stops_here(y, w2, r, e)
    case False{}:
      {==}

# LAW: a field that is not fit stops the request, whatever fields come
# before it
law fields_stop:
  for before: List<&2, Http.Header>
  for +name: String
  for +value: String
  for +after: List<&2, Http.Header>
  for e: {Bool.and(Safe.token(name), Safe.value(value)) == False{} : Bool}
  {stopped(Spec.wire.unfit.fields(
    List.append(&2, Http.Header, before, Http.H{name, value} <> after)))
    == True{} : Bool}

# the first field that is not fit, or one before it, stops the request
def fields_stop(before, name, value, after, e):
  match before:
    case []:
      stops_pair(Safe.token(name), Safe.value(value), Spec.wire.no.name(name),
        Spec.wire.no.value(name), Spec.wire.unfit.fields(after), e)
    case Http.H{+n, +v} <> +t:
      +rest = Spec.wire.unfit.fields(
        List.append(&2, Http.Header, t, Http.H{name, value} <> after))
      stops_later(Safe.token(n), Spec.wire.no.name(n),
        Spec.wire.unfit.or(Safe.value(v), Spec.wire.no.value(n), _v => rest),
        stops_later(Safe.value(v), Spec.wire.no.value(n), rest,
          fields_stop(t, name, value, after, e)))

def Laws.plan_refuses_field(method, l, before, name, value, after, b, e):
  match l:
    case Url.Bad{why}:
      {==}
    case Url.Loc{+scheme, +host, port, +path}:
      +hs = List.append(&2, Http.Header, before, Http.H{name, value} <> after)
      refused(Spec.wire.unfit(method, scheme, host, path, hs),
        _u => Spec.wire.exchange.body(method, Url.Loc{scheme, host, port, path},
          hs, b),
        stops_later(Url.is_http(scheme), Spec.wire.no.scheme(), after_scheme(method, host, path, hs),
          stops_later(Safe.token(method), Spec.wire.no.method(),
            after_method(host, path, hs),
            stops_later(Safe.word(host), Spec.wire.no.host(),
              after_host(path, hs),
              stops_later(Safe.word(path), Spec.wire.no.path(),
                Spec.wire.unfit.fields(hs),
                fields_stop(before, name, value, after, e))))))

# --- what is sent ---

# a fit part leaves the request to the rest of the check
def passes(
  x: Bool,
  why: String,
  r: Maybe<&2, String>,
  e: {x == True{} : Bool}
) -> {Spec.wire.unfit.or(x, why, _u => r) == r : Maybe<&2, String>}:
  %Equal.sym(Bool, x, True{}, e)
    : {Spec.wire.unfit.or(_, why, _u => r) == r : Maybe<&2, String>}
  {==}

def Laws.fields_pass(name, value, t, en, ev):
  +rest = Spec.wire.unfit.fields(t)
  +mid = Spec.wire.unfit.or(Safe.value(value), Spec.wire.no.value(name),
    _v => rest)
  Equal.trans(Maybe<&2, String>,
    Spec.wire.unfit.or(Safe.token(name), Spec.wire.no.name(name), _u => mid),
    mid, rest, passes(Safe.token(name), Spec.wire.no.name(name), mid, en),
    passes(Safe.value(value), Spec.wire.no.value(name), rest, ev))

# a request whose every part is fit has no reason not to be sent
def unfit_none(
  +method: String,
  +scheme: String,
  +host: String,
  +path: String,
  +hs: List<&2, Http.Header>,
  es: {Url.is_http(scheme) == True{} : Bool},
  em: {Safe.token(method) == True{} : Bool},
  eh: {Safe.word(host) == True{} : Bool},
  ep: {Safe.word(path) == True{} : Bool},
  ef: {Spec.wire.unfit.fields(hs) == None{} : Maybe<&2, String>}
) -> {Spec.wire.unfit(method, scheme, host, path, hs) == None{} : Maybe<&2, String>}:
  +fields = Spec.wire.unfit.fields(hs)
  +p = Spec.wire.unfit.or(Safe.word(path), Spec.wire.no.path(), _w => fields)
  +h = Spec.wire.unfit.or(Safe.word(host), Spec.wire.no.host(), _v => p)
  +m = Spec.wire.unfit.or(Safe.token(method), Spec.wire.no.method(), _u => h)
  Equal.trans(Maybe<&2, String>, Spec.wire.unfit(method, scheme, host, path, hs), m,
    None{}, passes(Url.is_http(scheme), Spec.wire.no.scheme(), m, es),
    Equal.trans(Maybe<&2, String>, m, h, None{}, passes(Safe.token(method), Spec.wire.no.method(), h, em),
    Equal.trans(Maybe<&2, String>, h, p, None{},
      passes(Safe.word(host), Spec.wire.no.host(), p, eh),
      Equal.trans(Maybe<&2, String>, p, fields, None{},
        passes(Safe.word(path), Spec.wire.no.path(), fields, ep), ef))))

def Laws.plan_sends(method, scheme, host, port, path, hs, b, es, em, eh, ep, ef):
  %Equal.sym(Maybe<&2, String>, Spec.wire.unfit(method, scheme, host, path, hs),
    None{}, unfit_none(method, scheme, host, path, hs, es, em, eh, ep, ef))
    : {Spec.wire.plan.of(_, _u => Spec.wire.exchange.body(method,
      Url.Loc{scheme, host, port, path}, hs, b))
      == Spec.wire.exchange.body(method, Url.Loc{scheme, host, port, path},
        hs, b) : Spec.Exchange}
  {==}

# --- over a pool ---

# LAW: the two GETs are sent or not alike, whatever the verdict on them is
law kept_alike:
  for why: Maybe<&2, String>
  for +scheme: String
  for +host: String
  for +port: U32
  for +path: String
  for +hs: List<&2, Http.Header>
  {Spec.wire.exchange.method(Spec.wire.plan.of(why,
    _u => Spec.wire.exchange.kept(Url.Loc{scheme, host, port, path}, hs)))
    == Spec.wire.exchange.method(Spec.wire.plan.of(why,
      _u => Spec.wire.exchange.body("GET", Url.Loc{scheme, host, port, path},
        hs, Body.ShapeText{""}))) : Maybe<&2, String>}

# both are sent when there is no reason not to, and neither when there is
def kept_alike(why, scheme, host, port, path, hs):
  match why:
    case None{}:
      {==}
    case Some{w}:
      {==}

def Laws.kept_judged_alike(l, hs):
  match l:
    case Url.Bad{why}:
      {==}
    case Url.Loc{+scheme, +host, +port, +path}:
      kept_alike(Spec.wire.unfit("GET", scheme, host, path, hs), scheme, host, port,
        path, hs)

def Laws.kept_sends(scheme, host, port, path, hs, es, eh, ep, ef):
  %Equal.sym(Maybe<&2, String>, Spec.wire.unfit("GET", scheme, host, path, hs),
    None{}, unfit_none("GET", scheme, host, path, hs, es, {==}, eh, ep, ef))
    : {Spec.wire.plan.of(_, _u => Spec.wire.exchange.kept(
      Url.Loc{scheme, host, port, path}, hs))
      == Spec.wire.exchange.kept(Url.Loc{scheme, host, port, path}, hs)
      : Spec.Exchange}
  {==}
