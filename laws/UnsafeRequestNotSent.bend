# The client sends a request only when the URL's scheme is http or https and
# each part of it stands where it is written: the method is a token (RFC 9110
# §9.1), the URL's host and its path
# with the query are each one word (not empty, with no space and no control
# character, RFC 9112 §3), and each header field the caller gave has a token
# for its name (§5.1) and a value with no CR, LF or NUL (§5.5). Any other
# request is not sent at all: nothing is connected to, and the reason is
# reported. So text from elsewhere that a caller puts in a URL or a header
# value cannot add a field, a line or a second request to what is sent. A
# request that passes is exactly the one the client would have written before
# (laws/RequestLineAndHost.bend, laws/OctetBodiesSentUnchanged.bend). A GET
# over a pool is judged the same way (laws/KeptGetIsAGet.bend). The client
# and the pool send what `wire.plan` and `wire.plan.kept` decide (trusted in
# src/client.bend, trusted in src/pool.bend). A redirect is judged like any
# other URL, so a server cannot have such a request sent either.
#
# also rests on: laws/ReplyFieldsKeepTheirLine.bend (what a value may hold)
import Base
import ../src/http.bend as Http
import ../src/url.bend as Url
import ../src/body.bend as Body
import ../src/safe.bend as Safe
import ../src/wirespec.bend as Spec

# --- a word and a token ---

# LAW (RFC 9112 §3): a space or a control character (up to 0x20, or 0x7F)
# anywhere keeps a string from being a word
law word_refuses_gap:
  for +a: String
  for +cp: U32
  for +b: String
  for e: {Bool.or(U32.is_le(cp, 32), U32.is_eq(cp, 127)) == True{} : Bool}
  {Safe.word(a ++ SCon{Chr{cp}, b}) == False{} : Bool}

# LAW: any other character starts a word when nothing or a word follows it
law word_passes_other:
  for +cp: U32
  for +t: String
  for e: {Bool.or(U32.is_le(cp, 32), U32.is_eq(cp, 127)) == False{} : Bool}
  for w: {Bool.or(String.is_empty(t), Safe.word(t)) == True{} : Bool}
  {Safe.word(SCon{Chr{cp}, t}) == True{} : Bool}

# LAW: an empty string is neither a word nor a token
law empty_is_neither:
  for +s: String
  for e: {String.is_empty(s) == True{} : Bool}
  {Bool.or(Safe.word(s), Safe.token(s)) == False{} : Bool}

# LAW (RFC 9110 §5.6.2): a character that is not a digit, a letter or one of
# the marks a token may hold, anywhere, keeps a string from being a token
law token_refuses_other:
  for +a: String
  for +cp: U32
  for +b: String
  for e: {Safe.tchar(cp) == False{} : Bool}
  {Safe.token(a ++ SCon{Chr{cp}, b}) == False{} : Bool}

# LAW: a token is a word, so it holds no space and no control character
law token_is_word:
  for +s: String
  for e: {Safe.token(s) == True{} : Bool}
  {Safe.word(s) == True{} : Bool}

# LAW (RFC 9110 §5.1): a `:`, which ends a field name, is in no token
law token_refuses_colon:
  for +a: String
  for +b: String
  {Safe.token(a ++ ":" ++ b) == False{} : Bool}

# --- what is not sent ---

# LAW: a URL that does not parse sends nothing and keeps its reason
law plan_bad_url:
  for +method: String
  for +why: String
  for +hs: List<&2, Http.Header>
  for +b: Body.Shape
  {Spec.wire.plan(method, Url.Bad{why}, hs, b) == Spec.NoUrl{why}
    : Spec.Exchange}

# LAW: a method that is not a token sends nothing
law plan_refuses_method:
  for +method: String
  for +l: Url.Loc
  for +hs: List<&2, Http.Header>
  for +b: Body.Shape
  for e: {Safe.token(method) == False{} : Bool}
  {Spec.wire.exchange.method(Spec.wire.plan(method, l, hs, b)) == None{}
    : Maybe<&2, String>}

# LAW: a scheme other than http and https sends nothing, so a URL that says
# `htttps` or `ftp` is not sent as plain HTTP
law plan_refuses_scheme:
  for +method: String
  for +scheme: String
  for +host: String
  for +port: U32
  for +path: String
  for +hs: List<&2, Http.Header>
  for +b: Body.Shape
  for e: {Bool.or(String.eq(scheme, "http"), String.eq(scheme, "https")) == False{} : Bool}
  {Spec.wire.exchange.method(
    Spec.wire.plan(method, Url.Loc{scheme, host, port, path}, hs, b))
    == None{} : Maybe<&2, String>}

# LAW: a host that is not one word sends nothing
law plan_refuses_host:
  for +method: String
  for +scheme: String
  for +host: String
  for +port: U32
  for +path: String
  for +hs: List<&2, Http.Header>
  for +b: Body.Shape
  for e: {Safe.word(host) == False{} : Bool}
  {Spec.wire.exchange.method(
    Spec.wire.plan(method, Url.Loc{scheme, host, port, path}, hs, b))
    == None{} : Maybe<&2, String>}

# LAW: a path that is not one word sends nothing
law plan_refuses_path:
  for +method: String
  for +scheme: String
  for +host: String
  for +port: U32
  for +path: String
  for +hs: List<&2, Http.Header>
  for +b: Body.Shape
  for e: {Safe.word(path) == False{} : Bool}
  {Spec.wire.exchange.method(
    Spec.wire.plan(method, Url.Loc{scheme, host, port, path}, hs, b))
    == None{} : Maybe<&2, String>}

# LAW: a field whose name is not a token, or whose value holds a CR, LF or
# NUL, sends nothing, wherever it is among the caller's fields
law plan_refuses_field:
  for +method: String
  for +l: Url.Loc
  for +before: List<&2, Http.Header>
  for +name: String
  for +value: String
  for +after: List<&2, Http.Header>
  for +b: Body.Shape
  for e: {Bool.and(Safe.token(name), Safe.value(value)) == False{} : Bool}
  {Spec.wire.exchange.method(Spec.wire.plan(method, l,
    List.append(&2, Http.Header, before, Http.H{name, value} <> after), b))
    == None{} : Maybe<&2, String>}

# --- what is sent ---

# LAW: fields with a token for a name and a fit value pass, each leaving the
# verdict to the ones after it
law fields_pass:
  for +name: String
  for +value: String
  for +t: List<&2, Http.Header>
  for en: {Safe.token(name) == True{} : Bool}
  for ev: {Safe.value(value) == True{} : Bool}
  {Spec.wire.unfit.fields(Http.H{name, value} <> t)
    == Spec.wire.unfit.fields(t) : Maybe<&2, String>}

# LAW: a request whose every part is fit is sent, as it was written before
law plan_sends:
  for +method: String
  for +scheme: String
  for +host: String
  for +port: U32
  for +path: String
  for +hs: List<&2, Http.Header>
  for +b: Body.Shape
  for es: {Bool.or(String.eq(scheme, "http"), String.eq(scheme, "https")) == True{} : Bool}
  for em: {Safe.token(method) == True{} : Bool}
  for eh: {Safe.word(host) == True{} : Bool}
  for ep: {Safe.word(path) == True{} : Bool}
  for ef: {Spec.wire.unfit.fields(hs) == None{} : Maybe<&2, String>}
  {Spec.wire.plan(method, Url.Loc{scheme, host, port, path}, hs, b)
    == Spec.wire.exchange.body(method, Url.Loc{scheme, host, port, path}, hs, b)
    : Spec.Exchange}

# --- over a pool ---

# LAW: a GET over a pool is sent exactly when the same GET on a connection of
# its own is
law kept_judged_alike:
  for +l: Url.Loc
  for +hs: List<&2, Http.Header>
  {Spec.wire.exchange.method(Spec.wire.plan.kept(l, hs))
    == Spec.wire.exchange.method(
      Spec.wire.plan("GET", l, hs, Body.ShapeText{""})) : Maybe<&2, String>}

# LAW: a fit GET over a pool is the one the pool wrote before
law kept_sends:
  for +scheme: String
  for +host: String
  for +port: U32
  for +path: String
  for +hs: List<&2, Http.Header>
  for es: {Bool.or(String.eq(scheme, "http"), String.eq(scheme, "https")) == True{} : Bool}
  for eh: {Safe.word(host) == True{} : Bool}
  for ep: {Safe.word(path) == True{} : Bool}
  for ef: {Spec.wire.unfit.fields(hs) == None{} : Maybe<&2, String>}
  {Spec.wire.plan.kept(Url.Loc{scheme, host, port, path}, hs)
    == Spec.wire.exchange.kept(Url.Loc{scheme, host, port, path}, hs)
    : Spec.Exchange}
