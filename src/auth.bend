# ezhttp/src/auth: Authorization header values, pure. Kept apart from client.bend
# (which reaches the wire effect) so the proof gate can import it.
import Base
import ./http.bend as Http
import ./b64.bend as B64
import ./wirespec.bend as Spec

# Authorization: Bearer … (RFC 6750)
def auth.bearer(token: String) -> Http.Header:
  Http.H{"Authorization", "Bearer " ++ token}

# Authorization: Basic … (RFC 7617, credentials are RFC 4648 Base64 of their
# UTF-8 octets: Base64 is of octets, so a character past U+00FF has to be
# written as octets first)
def auth.basic(user: String, password: String) -> Http.Header:
  Http.H{"Authorization", "Basic "
    ++ B64.b64.encode(Spec.wire.payload(user ++ ":" ++ password))}
