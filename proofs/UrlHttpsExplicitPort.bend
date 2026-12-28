# proofs of laws/UrlHttpsExplicitPort.bend
import Base
import ../src/url.bend as Url
import ../laws/UrlHttpsExplicitPort.bend as Laws
import ./lemmas/BaseEqualities.bend as M1

def Laws.port_explicit(_host, port, n, scheme, e, r):
  match port:
    case SNil{}:
      M1.eq.bit.absurd(&2, {Some{Url.dflt(scheme)} == Some{n} : Maybe<&2, U32>},
        Equal.cong(Maybe<&2, U32>, Bool, m => Maybe.is_some(&2, U32, m), None{}, Some{n}, e))
    case SCon{c, cs}:
      %Equal.sym(Maybe<&2, U32>, U32.read(SCon{c, cs}), Some{n}, e)
        : {Url.port.num(_) == Some{n} : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_le(n, 65535), True{}, r)
        : {Bool.pick(Maybe<&2, U32>, _, Some{n}, None{}) == Some{n} : Maybe<&2, U32>}
      {==}
