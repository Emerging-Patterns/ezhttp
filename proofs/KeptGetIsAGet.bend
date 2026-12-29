# proofs of laws/KeptGetIsAGet.bend
import Base
import ../src/http.bend as Http
import ../laws/KeptGetIsAGet.bend as Laws
import ./lemmas/HeaderFieldSlots.bend as Slots

def Laws.kept_exchange(_scheme, _host, _port, _path, _hs):
  {==}

# LAW: what a name's fields are after a list does not depend on the rest of
# that list, only on their own fields of the name
law swap_after:
  for +f: Http.Field
  for +s: List<&2, Http.Header>
  for +x: List<&2, Http.Header>
  for +y: List<&2, Http.Header>
  for +e: {Http.fields.of(f, x) == Http.fields.of(f, y) : List<&2, Http.Header>}
  {Http.fields.of(f, List.append(&2, Http.Header, s, x))
    == Http.fields.of(f, List.append(&2, Http.Header, s, y))
    : List<&2, Http.Header>}

def swap_after(f, s, x, y, e):
  match s:
    case []:
      e
    case +h <> +t:
      Equal.cong(List<&2, Http.Header>, List<&2, Http.Header>,
        r => Http.fields.put(Http.field.same(f, Http.header.field(h)), h, r),
        Http.fields.of(f, List.append(&2, Http.Header, t, x)),
        Http.fields.of(f, List.append(&2, Http.Header, t, y)),
        swap_after(f, t, x, y, e))

# LAW: a list with no fields of a name adds none in front of others
law gone_before:
  for +f: Http.Field
  for +s: List<&2, Http.Header>
  for +x: List<&2, Http.Header>
  for +e: {[] == Http.fields.of(f, s) : List<&2, Http.Header>}
  {Http.fields.of(f, List.append(&2, Http.Header, s, x))
    == Http.fields.of(f, x) : List<&2, Http.Header>}

def gone_before(f, s, x, e):
  %Slots.hd.of_app.r(f, s, x) : {_ == Http.fields.of(f, x) : List<&2, Http.Header>}
  %e : {List.append(&2, Http.Header, _, Http.fields.of(f, x))
    == Http.fields.of(f, x) : List<&2, Http.Header>}
  {==}

# the fields after Connection in a kept GET: the caller's others, and no
# Content-Length, as there is no body
def rest(hs: List<&2, Http.Header>) -> List<&2, Http.Header>:
  List.append(&2, Http.Header, Http.fields.of(Http.FOther{}, hs), [])

# LAW: none of them is a Connection field
law rest_conn:
  for +hs: List<&2, Http.Header>
  {Http.fields.of(Http.FConn{}, rest(hs)) == [] : List<&2, Http.Header>}

def rest_conn(hs):
  gone_before(Http.FConn{}, Http.fields.of(Http.FOther{}, hs), [],
    Equal.sym(List<&2, Http.Header>,
      Http.fields.of(Http.FConn{}, Http.fields.of(Http.FOther{}, hs)), [],
      Slots.hd.disj(Http.FConn{}, Http.FOther{}, {==}, hs)))

# the caller's fields of a name, or its default
def slot(+g: Http.Field, +hs: List<&2, Http.Header>, d: Http.Header) -> List<&2, Http.Header>:
  Http.fields.or(Http.fields.of(g, hs), [d])

# LAW: a slot of another name holds no Connection field
law slot_conn:
  for +g: Http.Field
  for +hs: List<&2, Http.Header>
  for +d: Http.Header
  for +e: {False{} == Http.field.same(Http.FConn{}, g) : Bool}
  for +ed: {Http.fields.of(Http.FConn{}, [d]) == [] : List<&2, Http.Header>}
  {[] == Http.fields.of(Http.FConn{}, slot(g, hs, d)) : List<&2, Http.Header>}

def slot_conn(g, hs, d, e, ed):
  Slots.hd.or_gone(Http.FConn{}, Http.fields.of(g, hs), [d],
    Slots.hd.disj(Http.FConn{}, g, e, hs), ed)

# the fields from Connection on
def tail(conn: String, hs: List<&2, Http.Header>) -> List<&2, Http.Header>:
  Http.H{"Connection", conn} <> rest(hs)

# the fields from Accept on
def tail3(conn: String, +hs: List<&2, Http.Header>) -> List<&2, Http.Header>:
  List.append(&2, Http.Header, slot(Http.FAccept{}, hs, Http.H{"Accept", "*/*"}),
    tail(conn, hs))

# the fields from User-Agent on
def tail2(conn: String, +hs: List<&2, Http.Header>) -> List<&2, Http.Header>:
  List.append(&2, Http.Header,
    slot(Http.FAgent{}, hs, Http.H{"User-Agent", "ezhttp"}), tail3(conn, hs))

# LAW: what a kept GET says of its connection is all that is said of it
law tail_conn:
  for +hs: List<&2, Http.Header>
  {Http.fields.of(Http.FConn{}, tail("keep-alive", hs))
    == [Http.H{"Connection", "keep-alive"}] : List<&2, Http.Header>}

def tail_conn(hs):
  Equal.cong(List<&2, Http.Header>, List<&2, Http.Header>,
    r => Http.H{"Connection", "keep-alive"} <> r,
    Http.fields.of(Http.FConn{}, rest(hs)), [], rest_conn(hs))

def Laws.kept_conn(host, hs):
  +F = Http.fields.of(Http.FConn{}, tail2("keep-alive", hs))
  Equal.trans(List<&2, Http.Header>,
    Http.fields.of(Http.FConn{},
      Http.request.fields.on("GET", "keep-alive", host, hs, 0n)), F,
    [Http.H{"Connection", "keep-alive"}],
    gone_before(Http.FConn{}, slot(Http.FHost{}, hs, Http.H{"Host", host}),
      tail2("keep-alive", hs),
      slot_conn(Http.FHost{}, hs, Http.H{"Host", host}, {==}, {==})),
    Equal.trans(List<&2, Http.Header>, F,
      Http.fields.of(Http.FConn{}, tail3("keep-alive", hs)),
      [Http.H{"Connection", "keep-alive"}],
      gone_before(Http.FConn{},
        slot(Http.FAgent{}, hs, Http.H{"User-Agent", "ezhttp"}),
        tail3("keep-alive", hs),
        slot_conn(Http.FAgent{}, hs, Http.H{"User-Agent", "ezhttp"}, {==}, {==})),
      Equal.trans(List<&2, Http.Header>,
        Http.fields.of(Http.FConn{}, tail3("keep-alive", hs)),
        Http.fields.of(Http.FConn{}, tail("keep-alive", hs)),
        [Http.H{"Connection", "keep-alive"}],
        gone_before(Http.FConn{},
          slot(Http.FAccept{}, hs, Http.H{"Accept", "*/*"}),
          tail("keep-alive", hs),
          slot_conn(Http.FAccept{}, hs, Http.H{"Accept", "*/*"}, {==}, {==})),
        tail_conn(hs))))

# LAW: the fields of any other name do not see what Connection says
law tail_others:
  for +f: Http.Field
  for +hs: List<&2, Http.Header>
  for +e: {False{} == Http.field.same(f, Http.FConn{}) : Bool}
  {Http.fields.of(f, tail("keep-alive", hs)) == Http.fields.of(f, tail("close", hs))
    : List<&2, Http.Header>}

def tail_others(f, hs, e):
  %e : {Http.fields.put(_, Http.H{"Connection", "keep-alive"}, Http.fields.of(f, rest(hs)))
    == Http.fields.put(_, Http.H{"Connection", "close"}, Http.fields.of(f, rest(hs)))
    : List<&2, Http.Header>}
  {==}

def Laws.kept_others(f, host, hs, e):
  swap_after(f, slot(Http.FHost{}, hs, Http.H{"Host", host}),
    tail2("keep-alive", hs), tail2("close", hs),
    swap_after(f, slot(Http.FAgent{}, hs, Http.H{"User-Agent", "ezhttp"}),
      tail3("keep-alive", hs), tail3("close", hs),
      swap_after(f, slot(Http.FAccept{}, hs, Http.H{"Accept", "*/*"}),
        tail("keep-alive", hs), tail("close", hs), tail_others(f, hs, e))))
