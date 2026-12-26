# A connection is kept after a response only when the next response on it
# must start at the next octet. That is when the final head is HTTP/1.1, its
# status is 200 or more (a 1xx has its response still to come), none of its
# Connection fields names `close` (RFC 9112 §9.3, §9.6), and the octets
# received after the head are exactly its body: none for a response that has
# no body (HEAD, 204, 304), and exactly Content-Length for one framed by it.
# With an octet too many or too few, the connection is not kept, so octets a
# server sent past a response are never read as the answer to another
# request. A torn response's connection is not kept, nor one whose body runs
# to the close or is chunked. (A chunked one could be, once the end of its
# trailer is counted.)
import Base
import ../src/http.bend as Http
import ../src/keep.bend as Keep

# LAW: a response is judged by its final head's plan
# (laws/HeadPlannedBeforeBody.bend): kept when the head leaves the connection
# open, the status is 200 or more, and the octets after it are exactly the
# body
law kept_planned:
  for +asked: Bool
  for +ls: List<&2, String>
  for +n: U32
  for hs: List<&2, Http.Header>
  for +f: Http.Frame
  for +after: Nat
  for e: {Http.Planned{n, hs, f} == Http.head.final(asked, ls) : Http.Plan}
  {Keep.keep.reply(asked, ls, after)
    == Bool.and(Keep.keep.head(ls),
      Bool.and(U32.is_ge(n, 200), Keep.keep.exact(f, after))) : Bool}

# LAW: a torn response's connection is not kept
law kept_torn:
  for +asked: Bool
  for +ls: List<&2, String>
  for why: String
  for +after: Nat
  for e: {Http.Unplanned{why} == Http.head.final(asked, ls) : Http.Plan}
  {Keep.keep.reply(asked, ls, after) == False{} : Bool}

# LAW (RFC 9112 §9.3): a head that is not HTTP/1.1 does not leave its
# connection open
law head_version:
  for +ls: List<&2, String>
  for e: {False{} == String.starts_with(Http.first(ls), "HTTP/1.1 ") : Bool}
  {Keep.keep.head(ls) == False{} : Bool}

# LAW (RFC 9112 §9.6): nor does one with a Connection value that names
# `close`, wherever it stands among them
law head_close:
  for +ls: List<&2, String>
  for +a: List<&2, String>
  for +v: String
  for +b: List<&2, String>
  for +e: {Http.head.values(ls, "connection")
    == List.append(&2, String, a, v <> b) : List<&2, String>}
  for +c: {String.contains(String.to_lower(v), "close") == True{} : Bool}
  {Keep.keep.head(ls) == False{} : Bool}

# LAW (RFC 9112 §6.3 item 6): a body framed by Content-Length is exact only
# at that many octets
law exact_sized_only:
  for +n: Nat
  for +after: Nat
  for +e: {Keep.keep.exact(Http.Sized{n}, after) == True{} : Bool}
  {after == n : Nat}

# LAW: and is exact there
law exact_sized:
  for +n: Nat
  {Keep.keep.exact(Http.Sized{n}, n) == True{} : Bool}

# LAW (RFC 9112 §6.3 item 1): a response with no body is exact only when
# nothing follows its head
law exact_bare_only:
  for +after: Nat
  for +e: {Keep.keep.exact(Http.Bare{}, after) == True{} : Bool}
  {after == 0n : Nat}

# LAW (RFC 9112 §6.3 item 4): a chunked body is never exact
law exact_chunked:
  for after: Nat
  {Keep.keep.exact(Http.Chunked{}, after) == False{} : Bool}

# LAW (RFC 9112 §6.3 item 8): nor is one that runs to the close
law exact_closed:
  for after: Nat
  {Keep.keep.exact(Http.Closed{}, after) == False{} : Bool}
