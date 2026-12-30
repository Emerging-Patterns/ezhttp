# For every reply, the connection goes on after it only when the client can
# tell where it ends, and its head says which it is: `Connection: keep-alive`
# when the connection goes on, `Connection: close` when it ends (RFC 9112
# §9.3, §9.6). A reply ends at its blank line when it is bare
# (laws/BareRepliesWriteHeadOnly.bend); else after the octets its
# Content-Length names, which a connection that goes on needs for no octets
# too (§6.3); else after its last chunk, or, a streamed one to an HTTP/1.0
# client, at the close (laws/StreamedRepliesAreChunked.bend).
#
# So the connection ends after a reply whose own fields have a Connection
# option `close`, or a Content-Length or Transfer-Encoding beside the one the
# server writes, unless it is bare; after a streamed one to an HTTP/1.0
# client, which does not know chunks (§6.1); and after one whose status is
# under 200, which a client takes for an interim one with another to come
# (RFC 9110 §15.2), or over 999. The head of a reply after which the
# connection ends is that of laws/ReplyHeadFramesBody.bend.
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step

# --- which replies the connection goes on after ---

# LAW: a reply ends a connection or leaves what comes next as it is: it never
# changes which octets are the next request's
law reply_same:
  for n: Next.Next
  for +bare: Bool
  for +stream: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for e: {True{} == Next.next.on(Next.next.reply(n, bare, stream, status, hs))
    : Bool}
  {Next.next.reply(n, bare, stream, status, hs) == n : Next.Next}

# LAW: with no fields of its own, a reply whose head and octets are written at
# once leaves the connection as it is
law reply_goes:
  for +n: Next.Next
  for bare: Bool
  for +status: U32
  for e: {True{} == Next.next.final(status) : Bool}
  {Next.next.reply(n, bare, False{}, status, []) == n : Next.Next}

# LAW (RFC 9112 §9.6): a reply that says `close` itself ends it
law reply_closes:
  for n: Next.Next
  for +bare: Bool
  for +stream: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +e: {True{} == Next.next.option(Next.next.values(hs, "connection"),
    "close") : Bool}
  {Next.next.reply(n, bare, stream, status, hs) == Next.Ends{} : Next.Next}

# LAW (RFC 9112 §6.3): so does one that has a body and says itself how long
# it is
law reply_says:
  for n: Next.Next
  for +stream: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +e: {True{} == Next.next.says(hs) : Bool}
  {Next.next.reply(n, False{}, stream, status, hs) == Next.Ends{} : Next.Next}

# LAW (RFC 9112 §6.1): so does a streamed one to an HTTP/1.0 client
law reply_old:
  for +left: String
  for +status: U32
  for +hs: List<&2, Http.Header>
  {Next.next.reply(Next.Goes{True{}, left}, False{}, True{}, status, hs)
    == Next.Ends{} : Next.Next}

# LAW (RFC 9110 §15.2): so does one with a status that is not a final one
law reply_interim:
  for n: Next.Next
  for +bare: Bool
  for +stream: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +e: {False{} == Next.next.final(status) : Bool}
  {Next.next.reply(n, bare, stream, status, hs) == Next.Ends{} : Next.Next}

# --- the reply's own fields ---

# LAW (RFC 9110 §5.1): a Content-Length of the reply's own is found among its
# fields, in any case
law says_length:
  for before: List<&2, Http.Header>
  for +name: String
  for +value: String
  for +after: List<&2, Http.Header>
  for +e: {True{} == String.eq(String.to_lower(Http.blanks.trim(name)),
    "content-length") : Bool}
  {Next.next.says(List.append(&2, Http.Header, before,
    Http.H{name, value} <> after)) == True{} : Bool}

# LAW (RFC 9110 §5.1): and so is a Transfer-Encoding
law says_coding:
  for before: List<&2, Http.Header>
  for +name: String
  for +value: String
  for +after: List<&2, Http.Header>
  for +e: {True{} == String.eq(String.to_lower(Http.blanks.trim(name)),
    "transfer-encoding") : Bool}
  {Next.next.says(List.append(&2, Http.Header, before,
    Http.H{name, value} <> after)) == True{} : Bool}

# LAW (RFC 9110 §5.1, §5.3): and a Connection field's value among the values
# that are looked at for `close` (laws/ConnectionGoesOnWhenAsked.bend)
law values_found:
  for +name: String
  for +value: String
  for hs: List<&2, Http.Header>
  for +e: {True{} == String.eq(String.to_lower(Http.blanks.trim(name)),
    "connection") : Bool}
  {Next.next.values(Http.H{name, value} <> hs, "connection")
    == value <> Next.next.values(hs, "connection") : List<&2, String>}

# --- the head of a reply after which the connection goes on ---

# LAW (RFC 9112 §6.3, §9.3): it says so, and how many octets follow, 0 too
law kept_head:
  for +status: U32
  for hs: List<&2, Http.Header>
  for +n: Nat
  {Http.respond.head.for(True{}, False{}, status, hs, n)
    == "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ "Connection: keep-alive\r\n"
      ++ Http.headers.lines(Http.headers.flat(hs))
      ++ Http.headers.lines([Http.H{"Content-Length", Nat.show(n)}])
      ++ "\r\n" ++ "" : String}

# LAW (RFC 9110 §8.6): a bare one names no octets, as none follow
law kept_head_bare:
  for +status: U32
  for hs: List<&2, Http.Header>
  for +n: Nat
  {Http.respond.head.for(True{}, True{}, status, hs, n)
    == "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ "Connection: keep-alive\r\n"
      ++ Http.headers.lines(Http.headers.flat(hs)) ++ "" ++ "\r\n" ++ ""
    : String}

# LAW: a text reply is that head for the UTF-8 octets of its body, then the
# body
law kept_text:
  for +status: U32
  for hs: List<&2, Http.Header>
  for +body: String
  {Http.respond.for(True{}, False{}, status, hs, body)
    == "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ "Connection: keep-alive\r\n"
      ++ Http.headers.lines(Http.headers.flat(hs))
      ++ Http.headers.lines([Http.H{"Content-Length",
        Nat.show(Http.utf8.len(body))}])
      ++ "\r\n" ++ body : String}

# LAW: a bare one is its head alone
law kept_text_bare:
  for +on: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  {Http.respond.for(on, True{}, status, hs, body)
    == Http.respond.head.for(on, True{}, status, hs, 0n) : String}

# LAW (RFC 9112 §7.1): a streamed one is chunked, unless its status has no
# body
law kept_stream:
  for +status: U32
  for hs: List<&2, Http.Header>
  {Http.respond.stream.with(True{}, status, hs)
    == "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
      ++ "Connection: keep-alive\r\n"
      ++ Http.headers.lines(Http.headers.flat(hs))
      ++ Http.te.line(Bool.not(Http.status.nocontent(status)))
      ++ "\r\n" : String}

# --- the head of a reply after which it ends ---

# LAW: a text reply is the one the server writes of its own accord, shaped for
# the request's method (laws/HeadAndNoContentHaveNoBody.bend)
law ended_text:
  for +method: String
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  {Http.respond.for(False{}, Step.step.bare(method, status), status, hs, body)
    == Http.respond.of(Http.reply.for(method, Http.Reply{status, hs, body}))
    : String}

# LAW: the head of an octets reply is laws/ReplyHeadFramesBody.bend's
law ended_head:
  for bare: Bool
  for +status: U32
  for hs: List<&2, Http.Header>
  for +n: Nat
  {Http.respond.head.for(False{}, bare, status, hs, n)
    == Http.respond.head(status, hs, n) : String}

# LAW: and that of a streamed one laws/StreamedRepliesAreChunked.bend's
law ended_stream:
  for +status: U32
  for hs: List<&2, Http.Header>
  {Http.respond.stream.with(False{}, status, hs)
    == Http.respond.stream(status, hs) : String}
