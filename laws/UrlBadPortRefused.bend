# A URL whose authority has something after the host's `:` that is not one
# port number, up to 65535, does not parse: text that is no number, a number
# past the range, or a second `:`. So a request is never sent to the scheme's
# own port in place of the one that was asked for: nothing is sent
# (laws/UnsafeRequestNotSent.bend, plan_bad_url). An authority with a port,
# or with none (laws/UrlHttpDefaultPort.bend), gives that port
# (laws/UrlHttpsExplicitPort.bend).
#
# An IPv6 address in brackets has colons of its own; what follows its `]` is
# read by the same rule (laws/UrlIpv6Host.bend). One without brackets does not
# parse.
import Base
import ../src/url.bend as Url

# LAW (RFC 3986 §3.2.3): text after the colon that is no number is no port
law port_junk:
  for host: String
  for port: String
  for scheme: String
  for n: {String.is_empty(port) == False{} : Bool}
  for e: {U32.read(port) == None{} : Maybe<&2, U32>}
  {Url.port.of([host, port], scheme) == None{} : Maybe<&2, U32>}

# LAW: a number past 65535 is no port
law port_past_range:
  for host: String
  for port: String
  for scheme: String
  for +n: U32
  for e: {U32.read(port) == Some{n} : Maybe<&2, U32>}
  for r: {U32.is_le(n, 65535) == False{} : Bool}
  {Url.port.of([host, port], scheme) == None{} : Maybe<&2, U32>}

# LAW: a second colon leaves no port
law port_twice:
  for host: String
  for port: String
  for more: String
  for rest: List<&2, String>
  for scheme: String
  {Url.port.of(host <> port <> more <> rest, scheme) == None{} : Maybe<&2, U32>}

# LAW: an authority with no port in it gives no URL
law no_port_no_url:
  for +scheme: String
  for +au: List<&2, String>
  for path: String
  for e: {Url.port.of(au, scheme) == None{} : Maybe<&2, U32>}
  {Url.parse.auth(scheme, au, path) == Url.Bad{Url.port.bad()} : Url.Loc}

# LAW: any other gives the URL with that port, its scheme, host and path as
# they were read
law port_gives_url:
  for +scheme: String
  for +au: List<&2, String>
  for path: String
  for port: U32
  for e: {Url.port.of(au, scheme) == Some{port} : Maybe<&2, U32>}
  {Url.parse.auth(scheme, au, path) == Url.Loc{scheme, Url.host.of(au), port, path} : Url.Loc}
