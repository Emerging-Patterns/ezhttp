# ezhttp/src/url: a URL taken apart far enough for an HTTP request. Scheme, host,
# port, and an origin-form path (absolute-path, optional query). Userinfo is
# stripped. The fragment is not part of the request-target. An IPv6 host
# keeps its brackets, as a Host field writes it, and `dial` is the address
# without them (laws/UrlIpv6Host.bend). A port that is
# none is refused, not replaced by the scheme's own, which another server may
# be listening on (laws/UrlBadPortRefused.bend).
#
# Shape follows RFC 3986 URI generic syntax: scheme ":" hier-part, with
# hier-part as "//" authority path-abempty ["?" query] ["#" fragment]
# (RFC 3986 §3, §3.1, §3.2, §3.4, §3.5).
import Base
import ./safe.bend as Safe

# a url that came apart, or the reason it would not
type Loc is Data:
  Bad{why: String}
  Loc{scheme: String, host: String, port: U32, path: String}

# the port a scheme implies when the authority names none (RFC 3986 §3.2.3;
# HTTPS default 443 is the well-known TLS port, not re-specified here)
def dflt(scheme: String) -> U32:
  Bool.pick(U32, String.eq(scheme, "https"), 443, 80)

# is a scheme one ezhttp speaks? (spelled in lower case, as `parse` leaves it)
def is_http(+scheme: String) -> Bool:
  Bool.or(String.eq(scheme, "http"), String.eq(scheme, "https"))

# a number that can be a port: a socket takes 16 bits of it
def port.fit(+n: U32) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, U32.is_le(n, 65535), Some{n}, None{})

# a port that parsed, if it can be one
def port.num(got: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match got:
    case None{}:
      None{}
    case Some{n}:
      port.fit(n)

# the port the text after the colon names: the scheme's own when there is
# none (`port = *DIGIT`, RFC 3986 §3.2.3), and nothing when it is no port
def port.text(text: String, scheme: String) -> Maybe<&2, U32>:
  match text:
    case SNil{}:
      Some{dflt(scheme)}
    case SCon{c, cs}:
      port.num(U32.read(SCon{c, cs}))

# the port named after the colon, when there is one colon at most
def port.tail(ps: List<&2, String>, scheme: String) -> Maybe<&2, U32>:
  match ps:
    case []:
      Some{dflt(scheme)}
    case [h]:
      port.text(h, scheme)
    case _h <> _g <> _t:
      None{}

# the port an authority asked for, or the one its scheme implies; nothing
# when what follows its colon is no port
def port.of(ps: List<&2, String>, scheme: String) -> Maybe<&2, U32>:
  match ps:
    case []:
      Some{dflt(scheme)}
    case h <> t:
      port.tail(t, scheme)

# why a url whose port is no port did not come apart
def port.bad() -> String:
  "the URL's port is not a number up to 65535 (an IPv6 address goes in brackets)"

# the host an authority named: everything before the colon
def host.of(ps: List<&2, String>) -> String:
  match ps:
    case []:
      ""
    case h <> t:
      h

# the path a url asked for, "/" when it named none. The leading slash ended
# the authority, so it is put back. Absolute-path form matches RFC 3986
# path-absolute / path-abempty used with an authority (§3.3).
def path.of(ps: List<&2, String>) -> String:
  match ps:
    case []:
      "/"
    case h <> t:
      "/" ++ String.join(t, "/")

# the last piece, or "" when the split was empty
def auth.last.of(last: Maybe<&2, String>) -> String:
  match last:
    case None{}:
      ""
    case Some{hostport}:
      hostport

# the last `@`-separated piece (the hostport). Earlier pieces are userinfo.
def auth.last(ps: List<&2, String>) -> String:
  auth.last.of(List.last(&2, String, ps))

# userinfo is stripped: `user:pass@host` yields `host` (RFC 3986 §3.2.1)
def auth.host(authority: String) -> String:
  auth.last(String.split(authority, '@'))

# the first piece of a `#` split
def frag.drop.of(ps: List<&2, String>) -> String:
  match ps:
    case []:
      ""
    case hier <> _:
      hier

# everything before `#` (RFC 3986 §3.5). The fragment is not a request-target.
def frag.drop(s: String) -> String:
  frag.drop.of(String.split(s, '#'))

# the hier-part before `?`
def query.hier(ps: List<&2, String>) -> String:
  match ps:
    case []:
      ""
    case hier <> _:
      hier

# the query after the first `?`, with later `?` kept (RFC 3986 §3.4)
def query.text(ps: List<&2, String>) -> String:
  match ps:
    case []:
      ""
    case _ <> rest:
      String.join(rest, "?")

# origin-form path: absolute-path, then `?` query when the query is present
def path.target.of(path: String, query: String, empty: Bool) -> String:
  match empty:
    case True{}:
      path
    case False{}:
      path ++ "?" ++ query

# absolute-path ["?" query] (RFC 3986 §3.4, RFC 9112 §3.2.1)
def path.target(path: String, +query: String) -> String:
  path.target.of(path, query, String.is_empty(query))

# a url in pieces, once its port is known
def parse.port(
  got: Maybe<&2, U32>,
  scheme: String,
  host: String,
  path: String
) -> Loc:
  match got:
    case None{}:
      Bad{port.bad()}
    case Some{port}:
      Loc{scheme, host, port, path}

# a url whose authority is now split on its colon
def parse.auth(+scheme: String, +au: List<&2, String>, path: String) -> Loc:
  parse.port(port.of(au, scheme), scheme, host.of(au), path)

# --- an IPv6 host (`IP-literal`, RFC 3986 §3.2.2) ---

# the text up to a `]` and what follows it, when there is one
type Cut is Data:
  NoEnd{}
  Cut{inside: String, rest: String}

# a character put back in front of a cut's text
def v6.cut.keep(c: Char, got: Cut) -> Cut:
  match got:
    case NoEnd{}:
      NoEnd{}
    case Cut{inside, rest}:
      Cut{SCon{c, inside}, rest}

# a cut once it is known whether it ends at this character
def v6.cut.on(end: Bool, c: Char, t: String, more: Unit -> Cut) -> Cut:
  match end:
    case True{}:
      Cut{"", t}
    case False{}:
      v6.cut.keep(c, more(Unit{}))

# a string cut at its first `]`
def v6.cut(s: String) -> Cut:
  match s:
    case SNil{}:
      NoEnd{}
    case SCon{+c, +t}:
      v6.cut.on(Char.is_eq(c, ']'), c, t, _u => v6.cut(t))

# does a string hold a character?
def holds(s: String, +c: Char) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{+h, t}:
      Bool.or(Char.is_eq(h, c), holds(t, c))

# may a character stand in an IPv6 address: a hex digit, a `:`, or the `.` of
# an IPv4 address in its last part?
def v6.char(+c: Char) -> Bool:
  holds("0123456789abcdefABCDEF:.", c)

# does a string hold only such characters?
def v6.chars(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{+c, t}:
      Safe.all.step(v6.char(c), _u => v6.chars(t))

# is this what an address in brackets may be? A name has no `:` in it, so one
# in brackets is refused and never looked up. Which such texts are addresses
# is the connect's to say (src/wire.bend).
def v6.text(+s: String) -> Bool:
  Bool.and(v6.chars(s), holds(s, ':'))

# why a url whose brackets hold no address did not come apart
def v6.bad() -> String:
  "the URL's host opens with [ and is not an IPv6 address in brackets"

# the port after a `]`, once it is known whether a `:` comes first
def v6.port.on(colon: Bool, t: String, scheme: String) -> Maybe<&2, U32>:
  match colon:
    case True{}:
      port.text(t, scheme)
    case False{}:
      None{}

# the port after the `]`, read as any host's is, or the scheme's own
def v6.port(rest: String, scheme: String) -> Maybe<&2, U32>:
  match rest:
    case SNil{}:
      Some{dflt(scheme)}
    case SCon{c, t}:
      v6.port.on(Char.is_eq(c, ':'), t, scheme)

# a url once it is known whether its brackets hold an address
def parse.v6.on(
  ok: Bool,
  +scheme: String,
  inside: String,
  rest: String,
  path: String
) -> Loc:
  match ok:
    case True{}:
      parse.port(v6.port(rest, scheme), scheme, "[" ++ inside ++ "]", path)
    case False{}:
      Bad{v6.bad()}

# a url whose host opened with a `[`, cut at the `]`
def parse.v6(got: Cut, scheme: String, path: String) -> Loc:
  match got:
    case NoEnd{}:
      Bad{v6.bad()}
    case Cut{+inside, rest}:
      parse.v6.on(v6.text(inside), scheme, inside, rest, path)

# a string past its first character
def past(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{_c, t}:
      t

# does a host open with a `[`?
def bracketed(host: String) -> Bool:
  match host:
    case SNil{}:
      False{}
    case SCon{c, _t}:
      Char.is_eq(c, '[')

# a url once it is known whether its host is an address in brackets
def parse.host.on(
  six: Bool,
  scheme: String,
  hostport: String,
  path: String
) -> Loc:
  match six:
    case True{}:
      parse.v6(v6.cut(past(hostport)), scheme, path)
    case False{}:
      parse.auth(scheme, String.split(hostport, ':'), path)

# a url whose host and port are still one text
def parse.host(scheme: String, +hostport: String, path: String) -> Loc:
  parse.host.on(bracketed(hostport), scheme, hostport, path)

# the text a `]` ended, or the host as it is when none did
def dial.of(got: Cut, host: String) -> String:
  match got:
    case NoEnd{}:
      host
    case Cut{inside, _rest}:
      inside

# an address without its brackets, or any other host as it is
def dial.on(six: Bool, +host: String) -> String:
  match six:
    case True{}:
      dial.of(v6.cut(past(host)), host)
    case False{}:
      host

# what a client looks up and connects to for a host
def dial(+host: String) -> String:
  dial.on(bracketed(host), host)

# authority (userinfo stripped) and origin-form path
def parse.parts(scheme: String, +ps: List<&2, String>, query: String) -> Loc:
  parse.host(scheme, auth.host(host.of(ps)), path.target(path.of(ps), query))

# hier-part split on `?`
def parse.q(+scheme: String, +ps: List<&2, String>) -> Loc:
  parse.parts(scheme, String.split(query.hier(ps), '/'), query.text(ps))

# fragment stripped, then query split from the hier-part
def parse.hier(+scheme: String, +rest: String) -> Loc:
  parse.q(scheme, String.split(frag.drop(rest), '?'))

# what follows the scheme, once it is known whether it opens with `//`
def parse.body(+scheme: String, +rest: String, slashes: Bool) -> Loc:
  match slashes:
    case False{}:
      Bad{scheme ++ ":" ++ rest ++ " has no //"}
    case True{}:
      parse.hier(scheme, String.drop(rest, 2n))

# what follows the scheme, judged on its `//`
def parse.rest(+scheme: String, +rest: String) -> Loc:
  parse.body(scheme, rest, String.starts_with(rest, "//"))

# a url split on its colons: the first piece is the scheme, and a colon in the
# path survives because the rest is joined back up
def parse.scheme(ps: List<&2, String>) -> Loc:
  match ps:
    case []:
      Bad{"an empty url"}
    case h <> t:
      parse.rest(String.to_lower(h), String.join(t, ":"))

# a url in pieces, or the reason it is not one
def parse(url: String) -> Loc:
  parse.scheme(String.split(url, ':'))

# a parsed url on one line, for a test to read
def show(l: Loc) -> String:
  match l:
    case Bad{why}:
      "bad " ++ why
    case Loc{scheme, host, port, path}:
      scheme ++ " " ++ host ++ " " ++ U32.show(port) ++ " " ++ path
