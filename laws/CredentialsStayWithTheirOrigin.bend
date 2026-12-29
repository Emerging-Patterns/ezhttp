# When a redirect leads to another origin, the headers the client sends there
# (`redirect.headers`) are the caller's without `Authorization`, `Cookie`,
# `Proxy-Authorization` and `Host`, whatever the case of their names, and with
# every other one unchanged and in order (RFC 9110 §15.4: a client following
# a redirect should consider removing those). The server a URL leads to
# chooses the Location, so it would otherwise choose who gets the caller's
# token too. `Host` named the first server, not this one. On the same origin
# the headers are the caller's unchanged.
#
# An origin is a scheme, a host, whatever its case, and a port (RFC 9110
# §4.3.1). A redirect of one host from http on port 80 to https on port 443
# counts as staying: the headers have already been sent there, in the clear.
# A URL that does not parse is no origin.
#
# A caller's token under any other name, such as `X-Api-Key`, is not known to
# be one and goes along.
#
# also rests on: laws/RedirectsFollowLocation.bend
import Base
import ../src/http.bend as Http
import ../src/redirect.bend as Redirect
import ../src/url.bend as Url
import ./defs/Credentials.bend as Cred

# LAW (RFC 9110 §15.4): to another origin go exactly the headers that are not
# the first origin's, unchanged and in order
law other_origin:
  for +url: String
  for +next: String
  for hs: List<&2, Http.Header>
  for e: {False{} == Redirect.redirect.same(Url.parse(url), Url.parse(next))
    : Bool}
  {Redirect.redirect.headers(url, next, hs) == Cred.without(hs)
    : List<&2, Http.Header>}

# LAW (RFC 9110 §15.4): so none of those headers is found among them
law none_found:
  for hs: List<&2, Http.Header>
  for +name: String
  for +e: {True{} == Cred.credential(name) : Bool}
  {Http.headers.find(Cred.without(hs), name) == "" : String}

# LAW: on one origin the headers are the caller's
law same_origin:
  for +url: String
  for +next: String
  for hs: List<&2, Http.Header>
  for e: {True{} == Redirect.redirect.same(Url.parse(url), Url.parse(next))
    : Bool}
  {Redirect.redirect.headers(url, next, hs) == hs : List<&2, Http.Header>}

# --- what one origin is ---

# LAW (RFC 9110 §4.3.1): the same scheme, host and port are one origin,
# whatever the path
law same_parts:
  for +scheme: String
  for +host: String
  for +port: U32
  for path1: String
  for path2: String
  {Redirect.redirect.same(Url.Loc{scheme, host, port, path1},
    Url.Loc{scheme, host, port, path2}) == True{} : Bool}

# LAW (RFC 9110 §4.3.1): two hosts are never one origin
law other_host:
  for +scheme1: String
  for +host1: String
  for +port1: U32
  for path1: String
  for +scheme2: String
  for +host2: String
  for +port2: U32
  for path2: String
  for e: {False{} == String.eq(String.to_lower(host1), String.to_lower(host2))
    : Bool}
  {Redirect.redirect.same(Url.Loc{scheme1, host1, port1, path1},
    Url.Loc{scheme2, host2, port2, path2}) == False{} : Bool}

# LAW (RFC 9110 §4.3.1): nor are two ports of one host, but for the change
# from http to https on their own ports
law other_port:
  for +scheme1: String
  for +host1: String
  for +port1: U32
  for path1: String
  for +scheme2: String
  for +host2: String
  for +port2: U32
  for path2: String
  for e: {False{} == U32.is_eq(port1, port2) : Bool}
  for eu: {False{} == Cred.secured(scheme1, port1, scheme2, port2) : Bool}
  {Redirect.redirect.same(Url.Loc{scheme1, host1, port1, path1},
    Url.Loc{scheme2, host2, port2, path2}) == False{} : Bool}

# LAW (RFC 9110 §4.3.1): nor are two schemes, but for the same change
law other_scheme:
  for +scheme1: String
  for +host1: String
  for +port1: U32
  for path1: String
  for +scheme2: String
  for +host2: String
  for +port2: U32
  for path2: String
  for e: {False{} == String.eq(scheme1, scheme2) : Bool}
  for eu: {False{} == Cred.secured(scheme1, port1, scheme2, port2) : Bool}
  {Redirect.redirect.same(Url.Loc{scheme1, host1, port1, path1},
    Url.Loc{scheme2, host2, port2, path2}) == False{} : Bool}
