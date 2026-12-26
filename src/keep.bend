# ezhttp/src/keep: when a connection is kept for another request, which
# server it is kept for, and when a request that went over a kept connection
# is asked again on a new one. src/pool.bend acts on these answers.
import Base
import ./http.bend as Http

# --- which server ---

# the server a connection was made to: over TLS or not, the host, the port
type Origin is Data:
  Origin{secure: Bool, host: String, port: U32}

# whether two connections go to one server: the same scheme, host and port
# (laws/KeptConnectionIsOneServers.bend)
def keep.same(a: Origin, b: Origin) -> Bool:
  match a b:
    case Origin{sa, ha, pa} Origin{sb, hb, pb}:
      Bool.and(Cmp.is_eq(Bool.cmp(sa, sb)),
        Bool.and(U32.is_eq(pa, pb), String.eq(ha, hb)))

# --- when it is kept (laws/KeptOnlyWhenReadExactly.bend) ---

# whether any of a head's Connection values names `close` (RFC 9112 §9.6)
def keep.closes(vs: List<&2, String>) -> Bool:
  match vs:
    case []:
      False{}
    case v <> t:
      Bool.or(String.contains(String.to_lower(v), "close"), keep.closes(t))

# whether a head leaves its connection open (RFC 9112 §9.3): it is HTTP/1.1
# and names no `close`
def keep.head(+ls: List<&2, String>) -> Bool:
  Bool.and(String.starts_with(Http.first(ls), "HTTP/1.1 "),
    Bool.not(keep.closes(Http.head.values(ls, "connection"))))

# whether the octets received after a head are its body, with none left over.
# The end of a chunked body is not counted here, so one is never kept.
def keep.exact(f: Http.Frame, after: Nat) -> Bool:
  match f:
    case Http.Bare{}:
      Nat.is_eq(after, 0n)
    case Http.Sized{n}:
      Nat.is_eq(after, n)
    case Http.Chunked{}:
      False{}
    case Http.Closed{}:
      False{}

# the same, by what the head says of its response: a torn one is not kept,
# nor a 1xx one, which has its real response still to come
def keep.plan(p: Http.Plan, after: Nat) -> Bool:
  match p:
    case Http.Unplanned{_why}:
      False{}
    case Http.Planned{status, _headers, f}:
      Bool.and(U32.is_ge(status, 200), keep.exact(f, after))

# whether a connection is kept after a response with this final head and this
# many octets after it; `asked` is whether the request was a HEAD
def keep.reply(+asked: Bool, +ls: List<&2, String>, after: Nat) -> Bool:
  Bool.and(keep.head(ls), keep.plan(Http.head.final(asked, ls), after))

# --- when it is asked again (laws/KeptRequestAskedAgainOnce.bend) ---

# whether a request that got no response is made once more on a new
# connection: it went over a kept one, no octet came back, and it did not run
# out of time
def keep.again(kept: Bool, got: Nat, late: Bool) -> Bool:
  Bool.and(kept, Bool.and(Nat.is_eq(got, 0n), Bool.not(late)))
