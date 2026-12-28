# A URL's host may be an IPv6 address in brackets (RFC 3986 §3.2.2): hex
# digits, `:` and `.`, with a `:` among them. The brackets stay with the host,
# so the Host field names it as RFC 9110 §7.2 asks (`[::1]:8080`,
# laws/RequestLineAndHost.bend) and a redirect's URL is still one; the client
# connects to the address without them. What follows the `]` is nothing, for
# the scheme's port, or `:` and a port read as any other host's is
# (laws/UrlBadPortRefused.bend).
#
# Anything else that opens with a `[` does not parse: no `]`, text in the
# brackets that is no such address (a name is not looked up, and a zone
# identifier, `%25eth0`, is not supported), or text after the `]` that is no
# port. A host that does not open with a `[` is read as before.
#
# Not decided here: which such texts are addresses (`[1:2]` is none). The
# connect refuses one that is not (trusted in src/wire.bend).
import Base
import ./defs/CharacterAbsent.bend as Absent
import ./defs/CharactersFrom.bend as From
import ../src/url.bend as Url

# LAW: every URL's host and port are read by `parse.host`, once its userinfo
# and path are off
law url_host:
  for scheme: String
  for +ps: List<&2, String>
  for query: String
  {Url.parse.parts(scheme, ps, query)
    == Url.parse.host(scheme, Url.auth.host(Url.host.of(ps)), Url.path.target(Url.path.of(ps), query)) : Url.Loc}

# LAW: text may be an address exactly when it holds only hex digits, `:` and
# `.`, and a `:` among them
law v6_text:
  for +s: String
  {Url.v6.text(s)
    == Bool.and(From.only(s, "0123456789abcdefABCDEF:."), Bool.not(Absent.avoids(s, ':'))) : Bool}

# LAW: an address in brackets is the host, brackets and all, and what
# follows them gives the port
law v6_host:
  for scheme: String
  for +s: String
  for rest: String
  for path: String
  for +e: {Url.v6.text(s) == True{} : Bool}
  {Url.parse.host(scheme, "[" ++ s ++ "]" ++ rest, path)
    == Url.parse.port(Url.v6.port(rest, scheme), scheme, "[" ++ s ++ "]", path) : Url.Loc}

# LAW: nothing after the brackets gives the scheme's port
law v6_port_absent:
  for scheme: String
  {Url.v6.port("", scheme) == Some{Url.dflt(scheme)} : Maybe<&2, U32>}

# LAW: a `:` after them gives the port any other host would get from the same
# text
law v6_port_alike:
  for host: String
  for port: String
  for scheme: String
  {Url.v6.port(":" ++ port, scheme) == Url.port.of([host, port], scheme) : Maybe<&2, U32>}

# LAW: any other character after them gives none, and so no URL
law v6_port_junk:
  for c: Char
  for t: String
  for scheme: String
  for e: {Char.is_eq(c, ':') == False{} : Bool}
  {Url.v6.port(SCon{c, t}, scheme) == None{} : Maybe<&2, U32>}

# LAW: brackets around text (with no `]` in it) that is no address give no URL
law v6_refused:
  for scheme: String
  for +s: String
  for rest: String
  for path: String
  for c: {Absent.avoids(s, ']') == True{} : Bool}
  for e: {Url.v6.text(s) == False{} : Bool}
  {Url.parse.host(scheme, "[" ++ s ++ "]" ++ rest, path) == Url.Bad{Url.v6.bad()} : Url.Loc}

# LAW: a `[` with no `]` after it gives no URL
law v6_unclosed:
  for scheme: String
  for +s: String
  for path: String
  for e: {Absent.avoids(s, ']') == True{} : Bool}
  {Url.parse.host(scheme, "[" ++ s, path) == Url.Bad{Url.v6.bad()} : Url.Loc}

# LAW: any other host is split on its colon, as before
law other_host:
  for scheme: String
  for +hostport: String
  for path: String
  for e: {Url.bracketed(hostport) == False{} : Bool}
  {Url.parse.host(scheme, hostport, path)
    == Url.parse.auth(scheme, String.split(hostport, ':'), path) : Url.Loc}

# LAW: the client connects to the address without its brackets
law dial_v6:
  for +s: String
  for e: {Url.v6.text(s) == True{} : Bool}
  {Url.dial("[" ++ s ++ "]") == s : String}

# LAW: and to any other host as it is
law dial_other:
  for +host: String
  for e: {Url.bracketed(host) == False{} : Bool}
  {Url.dial(host) == host : String}
