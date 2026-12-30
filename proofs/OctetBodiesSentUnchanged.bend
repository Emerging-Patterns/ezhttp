# proofs of laws/OctetBodiesSentUnchanged.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/http.bend as Http
import ../src/wirespec.bend as Spec
import ../laws/OctetBodiesSentUnchanged.bend as Laws
import ./lemmas/HeaderFieldSlots.bend as M1
import ./lemmas/OctetsSentInTurn.bend as Sent

def Laws.exchange_body_text(_method, _l, _hs, _text):
  {==}

def Laws.exchange_body_empty(_method, _l, _hs):
  {==}

def Laws.exchange_body_octets(_method, _l, _hs, _n, _buf):
  {==}

def Laws.exchange_octets_bad(_method, _why, _hs, _n):
  {==}

def Laws.exchange_octets_loc(_method, _scheme, _host, _port, _path, _hs, _n):
  {==}

def Laws.request_head_at(_method, _secure, _host, _port, _path, _hs, _n):
  {==}

def Laws.fields_n(method, _host, _hs, _body):
  {==}

def Laws.fields_clen_n(method, host, hs, n):
  M1.hd.of_fields(Http.FClen{},
      Http.fields.or(Http.fields.of(Http.FHost{}, hs), [Http.H{"Host", host}]),
      Http.fields.or(Http.fields.of(Http.FAgent{}, hs),
        [Http.H{"User-Agent", "ezhttp"}]),
      Http.fields.or(Http.fields.of(Http.FAccept{}, hs),
        [Http.H{"Accept", "*/*"}]),
      Http.fields.of(Http.FOther{}, hs),
      Http.clen.field(n, Http.clen.unsaid(method, n)),
      [], [], [], [],
        Http.clen.field(n,
        Http.clen.unsaid(method, n)),
      M1.hd.or_gone(Http.FClen{}, Http.fields.of(Http.FHost{}, hs),
        [Http.H{"Host", host}],
      M1.hd.disj(Http.FClen{}, Http.FHost{}, {==}, hs), {==}),
      M1.hd.or_gone(Http.FClen{}, Http.fields.of(Http.FAgent{}, hs),
        [Http.H{"User-Agent", "ezhttp"}],
      M1.hd.disj(Http.FClen{}, Http.FAgent{}, {==}, hs), {==}),
      M1.hd.or_gone(Http.FClen{}, Http.fields.of(Http.FAccept{}, hs),
        [Http.H{"Accept", "*/*"}],
      M1.hd.disj(Http.FClen{}, Http.FAccept{}, {==}, hs), {==}),
      Equal.sym(List<&2, Http.Header>,
        Http.fields.of(Http.FClen{}, Http.fields.of(Http.FOther{}, hs)), [],
      M1.hd.disj(Http.FClen{}, Http.FOther{}, {==}, hs)),
      M1.hd.clen_self(n, Http.clen.unsaid(method, n)))

# --- what is sent ---

def Laws.payload_nil(_rest):
  {==}

def Laws.payload_cons(_cp, _t, _rest):
  {==}

def Laws.payload_is(req):
  +text = req
  Sent.sent_of(text, Spec.wire.plain(text, True{}), {==})

def Laws.payload_packed(req):
  +text = req
  %Equal.sym(Maybe<&2, U32>, Spec.wire.sized(text, 0, True{}),
    Bool.pick(Maybe<&2, U32>, Spec.wire.plain(text, True{}),
      Some{Bytes.count(text, 0)}, None{}),
    Sent.sized_plain(text, 0, True{}))
    : {Spec.wire.octets.of(text, _)
      == Bytes.from_string(Spec.wire.payload(text)) : Bytes.Bytes}
  Sent.packed_of(text, Spec.wire.plain(text, True{}))

def Laws.payload_len(text):
  Equal.trans(Nat, Http.utf8.len(text),
    String.length(Spec.wire.payload.text(text, "")),
    String.length(Spec.wire.payload(text)),
    Sent.len_go(text, 0n),
    Equal.cong(String, Nat, x => String.length(x),
      Spec.wire.payload.text(text, ""), Spec.wire.payload(text),
      Equal.sym(String, Spec.wire.payload(text),
        Spec.wire.payload.text(text, ""), Laws.payload_is(text))))
