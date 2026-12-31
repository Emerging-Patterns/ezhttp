# For every method, header lines and body, a request-target in absolute-form,
# an `http` or `https` URI, is taken (RFC 9112 §3.2.2: a server MUST accept
# it). The request is handed on as one in origin-form: its target is the URI's
# path and query, `/` when the path is empty, or `*` for an OPTIONS with no
# query (§3.2.4). Its Host is the URI's authority, and no Host field that was
# sent is kept. A URI whose authority names no host, or names a user
# (RFC 9110 §4.2), makes the request bad.
#
# An authority is what stands before the first `/` or `?`. These laws are of
# `ask.line`, which reads a request's first line; the server's reading of a
# head goes through the same `target.taken`.
import Base
import ../src/http.bend as Http

# whether a text can be an authority: it has no `/` and no `?`
def plain(a: String) -> Bool:
  match a:
    case SNil{}:
      True{}
    case SCon{c, cs}:
      Bool.and(Bool.not(Http.target.ends(c)), plain(cs))

# whether a field is a Host, in any case
def is_host(h: Http.Header) -> Bool:
  Http.H{name, _} = h
  String.eq(String.to_lower(name), "host")

# a field, unless it is a Host, before others
def kept(
  drop: Bool,
  h: Http.Header,
  rest: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match drop:
    case True{}:
      rest
    case False{}:
      h <> rest

# the header fields of the lines but for Host
def others(headers: List<&2, Http.Header>) -> List<&2, Http.Header>:
  match headers:
    case []:
      []
    case +h <> rest:
      kept(is_host(h), h, others(rest))

# the request handed on for an absolute-form target of this authority
def handed(
  method: String,
  authority: String,
  target: String,
  +ls: List<&2, String>,
  body: String
) -> Http.Request:
  Http.ask.frame(method, target,
    Http.H{"host", authority} <> others(Http.head.list(ls)),
    Http.head.coding(ls), Http.head.values(ls, "content-length"), body)

# LAW (RFC 9112 §3.2.2): the path and query of an `http` URI are the target,
# and its authority is the Host
law ask_takes_http:
  for method: String
  for +a: String
  for +p: String
  for +ls: List<&2, String>
  for body: String
  for e: {True{} == plain(a) : Bool}
  for n: {True{} == Http.target.named(a) : Bool}
  {Http.ask.line(method, "http://" ++ (a ++ SCon{'/', p}), ls, body)
    == handed(method, a, SCon{'/', p}, ls, body) : Http.Request}

# LAW (RFC 9112 §3.2.2): as much for an `https` URI
law ask_takes_https:
  for method: String
  for +a: String
  for +p: String
  for +ls: List<&2, String>
  for body: String
  for e: {True{} == plain(a) : Bool}
  for n: {True{} == Http.target.named(a) : Bool}
  {Http.ask.line(method, "https://" ++ (a ++ SCon{'/', p}), ls, body)
    == handed(method, a, SCon{'/', p}, ls, body) : Http.Request}

# LAW (RFC 9112 §3.2.4): with an empty path and no query the target is `/`,
# and `*` for an OPTIONS
law ask_takes_empty_path:
  for +method: String
  for +a: String
  for +ls: List<&2, String>
  for body: String
  for e: {True{} == plain(a) : Bool}
  for n: {True{} == Http.target.named(a) : Bool}
  {Http.ask.line(method, "http://" ++ a, ls, body)
    == handed(method, a,
      Bool.pick(String, String.eq(method, "OPTIONS"), "*", "/"), ls, body)
    : Http.Request}

# LAW (RFC 9112 §3.2.1): a query with an empty path comes after `/`
law ask_takes_query_alone:
  for method: String
  for +a: String
  for +q: String
  for +ls: List<&2, String>
  for body: String
  for e: {True{} == plain(a) : Bool}
  for n: {True{} == Http.target.named(a) : Bool}
  {Http.ask.line(method, "http://" ++ (a ++ SCon{'?', q}), ls, body)
    == handed(method, a, SCon{'/', SCon{'?', q}}, ls, body) : Http.Request}

# LAW (RFC 9110 §4.2): no host, or a user before it, is refused
law ask_rejects_unnamed:
  for +method: String
  for +a: String
  for +p: String
  for +ls: List<&2, String>
  for body: String
  for e: {True{} == plain(a) : Bool}
  for n: {False{} == Http.target.named(a) : Bool}
  {Http.ask.line(method, "http://" ++ (a ++ SCon{'/', p}), ls, body)
    == Http.Bad{"the request-target is not in origin-form"} : Http.Request}
