# proofs of laws/UrlBadPortRefused.bend
import Base
import ../src/url.bend as Url
import ../laws/UrlBadPortRefused.bend as Laws
import ./lemmas/BaseEqualities.bend as M1

def Laws.port_junk(_host, port, scheme, n, e):
  match port:
    case SNil{}:
      M1.eq.bit.absurd(&2, {Some{Url.dflt(scheme)} == None{} : Maybe<&2, U32>}, Equal.sym(Bool, True{}, False{}, n))
    case SCon{c, cs}:
      %Equal.sym(Maybe<&2, U32>, U32.read(SCon{c, cs}), None{}, e)
        : {Url.port.num(_) == None{} : Maybe<&2, U32>}
      {==}

def Laws.port_past_range(_host, port, scheme, n, e, r):
  match port:
    case SNil{}:
      M1.eq.bit.absurd(&2, {Some{Url.dflt(scheme)} == None{} : Maybe<&2, U32>},
        Equal.cong(Maybe<&2, U32>, Bool, m => Maybe.is_some(&2, U32, m), None{}, Some{n}, e))
    case SCon{c, cs}:
      %Equal.sym(Maybe<&2, U32>, U32.read(SCon{c, cs}), Some{n}, e)
        : {Url.port.num(_) == None{} : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_le(n, 65535), False{}, r)
        : {Bool.pick(Maybe<&2, U32>, _, Some{n}, None{}) == None{} : Maybe<&2, U32>}
      {==}

def Laws.port_twice(_host, _port, _more, _rest, _scheme):
  {==}

def Laws.no_port_no_url(scheme, au, path, e):
  %Equal.sym(Maybe<&2, U32>, Url.port.of(au, scheme), None{}, e)
    : {Url.parse.port(_, scheme, Url.host.of(au), path) == Url.Bad{Url.port.bad()} : Url.Loc}
  {==}

def Laws.port_gives_url(scheme, au, path, port, e):
  %Equal.sym(Maybe<&2, U32>, Url.port.of(au, scheme), Some{port}, e)
    : {Url.parse.port(_, scheme, Url.host.of(au), path) == Url.Loc{scheme, Url.host.of(au), port, path} : Url.Loc}
  {==}
