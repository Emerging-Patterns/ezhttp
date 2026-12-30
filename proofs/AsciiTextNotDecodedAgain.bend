# proofs of laws/AsciiTextNotDecodedAgain.bend
import Base
import ../src/http.bend as Http
import ../src/qs.bend as Qs
import ../laws/AsciiTextNotDecodedAgain.bend as Laws
import ./lemmas/PlainText.bend as Plain

# the walk says whether the octets are plain ASCII
law ascii_on:
  for t: String
  for ok: Bool
  for +e: {Qs.octets.ascii.go(t, True{}) == Plain.plain(t) : Bool}
  {Qs.octets.ascii.go(t, ok) == Bool.and(ok, Plain.plain(t)) : Bool}

def ascii_on(t, ok, e):
  match t ok:
    case _ True{}:
      e
    case SNil{} False{}:
      {==}
    case SCon{Chr{_}, _} False{}:
      {==}

law ascii_same:
  for s: String
  {Qs.octets.ascii.go(s, True{}) == Plain.plain(s) : Bool}

def ascii_same(s):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      ascii_on(t, U32.is_lt(c, 128), ascii_same(t))

law or_same:
  for +o: String
  for ascii: Bool
  for h: {Plain.plain(o) == ascii : Bool}
  {Qs.octets.text.or(o, ascii) == Qs.octets.text(o) : String}

def or_same(o, ascii, h):
  match ascii:
    case False{}:
      {==}
    case True{}:
      Equal.sym(String, Qs.octets.text(o), o, Plain.go(o, "", h))

def Laws.text(o):
  or_same(o, Qs.octets.ascii.go(o, True{}),
    Equal.sym(Bool, Qs.octets.ascii.go(o, True{}), Plain.plain(o),
      ascii_same(o)))

def Laws.headers(hs):
  match hs:
    case []:
      {==}
    case Http.H{+name, +value} <> +t:
      %Equal.sym(String, Qs.octets.text.quick(name), Qs.octets.text(name),
        Laws.text(name)) :
        {Http.H{_, Qs.octets.text.quick(value)} <> Qs.octets.headers.quick(t)
          == Qs.octets.headers(Http.H{name, value} <> t)
          : List<&2, Http.Header>}
      %Equal.sym(String, Qs.octets.text.quick(value), Qs.octets.text(value),
        Laws.text(value)) :
        {Http.H{Qs.octets.text(name), _} <> Qs.octets.headers.quick(t)
          == Qs.octets.headers(Http.H{name, value} <> t)
          : List<&2, Http.Header>}
      %Equal.sym(List<&2, Http.Header>, Qs.octets.headers.quick(t),
        Qs.octets.headers(t), Laws.headers(t)) :
        {Http.H{Qs.octets.text(name), Qs.octets.text(value)} <> _
          == Qs.octets.headers(Http.H{name, value} <> t)
          : List<&2, Http.Header>}
      {==}

def Laws.request(req):
  match req:
    case Http.Bad{_}:
      {==}
    case Http.Request{+method, +target, +headers, +body}:
      %Equal.sym(String, Qs.octets.text.quick(method), Qs.octets.text(method),
        Laws.text(method)) :
        {Http.Request{_, Qs.octets.text.quick(target),
          Qs.octets.headers.quick(headers), Qs.octets.text.quick(body)}
          == Http.Request{Qs.octets.text(method), Qs.octets.text(target),
            Qs.octets.headers(headers), Qs.octets.text(body)} : Http.Request}
      %Equal.sym(String, Qs.octets.text.quick(target), Qs.octets.text(target),
        Laws.text(target)) :
        {Http.Request{Qs.octets.text(method), _,
          Qs.octets.headers.quick(headers), Qs.octets.text.quick(body)}
          == Http.Request{Qs.octets.text(method), Qs.octets.text(target),
            Qs.octets.headers(headers), Qs.octets.text(body)} : Http.Request}
      %Equal.sym(List<&2, Http.Header>, Qs.octets.headers.quick(headers),
        Qs.octets.headers(headers), Laws.headers(headers)) :
        {Http.Request{Qs.octets.text(method), Qs.octets.text(target), _,
          Qs.octets.text.quick(body)}
          == Http.Request{Qs.octets.text(method), Qs.octets.text(target),
            Qs.octets.headers(headers), Qs.octets.text(body)} : Http.Request}
      %Equal.sym(String, Qs.octets.text.quick(body), Qs.octets.text(body),
        Laws.text(body)) :
        {Http.Request{Qs.octets.text(method), Qs.octets.text(target),
          Qs.octets.headers(headers), _}
          == Http.Request{Qs.octets.text(method), Qs.octets.text(target),
            Qs.octets.headers(headers), Qs.octets.text(body)} : Http.Request}
      {==}
