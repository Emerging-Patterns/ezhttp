import Base
import ../src/url.bend as Url

# For every host and scheme, an authority that names no port (no colon, or
# nothing after it) gets the port its scheme implies: 80, or 443 for https
# (laws/OtherSchemesDefaultTo80.bend, laws/HttpsDefaultsTo443.bend).

# LAW (RFC 3986 §3.2.3): an authority without a port takes the scheme's
law port_absent:
  for host: String
  for scheme: String
  {Url.port.of([host], scheme) == Some{Url.dflt(scheme)} : Maybe<&2, U32>}

# LAW (RFC 3986 §3.2.3): and so does one with a colon and no port after it
law port_empty:
  for host: String
  for scheme: String
  {Url.port.of([host, ""], scheme) == Some{Url.dflt(scheme)} : Maybe<&2, U32>}
