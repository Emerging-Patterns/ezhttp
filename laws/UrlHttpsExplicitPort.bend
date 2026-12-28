import Base
import ../src/url.bend as Url

# For every host, port text that reads as a number `n` up to 65535, and
# scheme, an authority split on its colon names port `n`, whatever the scheme
# would imply.

# LAW (RFC 3986 §3.2.3): an explicit port wins over the default
law port_explicit:
  for host: String
  for port: String
  for +n: U32
  for scheme: String
  for e: {U32.read(port) == Some{n} : Maybe<&2, U32>}
  for r: {U32.is_le(n, 65535) == True{} : Bool}
  {Url.port.of([host, port], scheme) == Some{n} : Maybe<&2, U32>}
