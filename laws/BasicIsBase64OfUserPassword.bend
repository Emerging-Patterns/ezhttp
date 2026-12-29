# For every user and password, Basic credentials (`auth.basic`) are the
# Authorization field `Basic ` and the Base64 (laws/Base64EncodesByQuantum.bend)
# of the UTF-8 octets of `user:password`, each character's in turn
# (laws/QuoteEscapesUtf8Bytes.bend says which octets those are). So `user` and
# `pass` are `Basic dXNlcjpwYXNz`, and `user` and `p€ss` are
# `Basic dXNlcjpw4oKsc3M=`, as curl and browsers send them.
import Base
import ../src/http.bend as Http
import ../src/auth.bend as Auth
import ../src/b64.bend as B64
import ../src/wirespec.bend as Spec

# LAW (RFC 7617 §2, §2.1): Basic credentials are Base64 of user:password in
# UTF-8
law basic_user_pass:
  for +user: String
  for +password: String
  {Auth.auth.basic(user, password)
    == Http.H{"Authorization", "Basic "
      ++ B64.b64.encode(Spec.wire.payload.text(user ++ ":" ++ password, ""))}
    : Http.Header}
