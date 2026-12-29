# proofs of laws/BasicIsBase64OfUserPassword.bend
import Base
import ../src/http.bend as Http
import ../src/b64.bend as B64
import ../src/wirespec.bend as Spec
import ../laws/BasicIsBase64OfUserPassword.bend as Laws
import ../laws/OctetBodiesSentUnchanged.bend as Sent
import ./OctetBodiesSentUnchanged.bend as PSent

def Laws.basic_user_pass(user, password):
  %Equal.sym(String, Spec.wire.payload(user ++ ":" ++ password),
    Spec.wire.payload.text(user ++ ":" ++ password, ""),
    Sent.payload_is(user ++ ":" ++ password))
    : {Http.H{"Authorization", "Basic " ++ B64.b64.encode(_)}
      == Http.H{"Authorization", "Basic "
        ++ B64.b64.encode(Spec.wire.payload.text(user ++ ":" ++ password, ""))}
      : Http.Header}
  {==}
