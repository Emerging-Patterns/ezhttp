# A GET over a connection that may be kept is the GET the client would send
# on a connection of its own, but for one field: it says `Connection:
# keep-alive` where that one says `Connection: close`. For every URL that
# parses and every header list, the exchange goes to the URL's own server,
# is read as the answer to a GET, and carries the request line, the header
# fields and a blank line, with no body. For every other field name, its
# fields of that name are exactly those of the request on a connection of its
# own (laws/RequestHeaderFieldsOrdered.bend), and a Connection field the
# caller gave is not sent.
#
# also rests on: laws/RequestHeaderFieldsOrdered.bend,
# laws/RequestLineAndHost.bend
import Base
import ../src/http.bend as Http
import ../src/url.bend as Url
import ../src/wirespec.bend as Spec

# LAW (RFC 9112 §3): the exchange for a URL that parses
law kept_exchange:
  for +scheme: String
  for +host: String
  for +port: U32
  for +path: String
  for +hs: List<&2, Http.Header>
  {Spec.wire.exchange.kept(Url.Loc{scheme, host, port, path}, hs)
    == Spec.Exchange{String.eq(scheme, "https"), Url.dial(host), port, "GET",
      "GET " ++ path ++ " HTTP/1.1\r\n"
        ++ Http.headers.lines(Http.request.fields.on("GET", "keep-alive",
          Http.authority(String.eq(scheme, "https"), host, port), hs, 0n))
        ++ "\r\n"}
    : Spec.Exchange}

# LAW (RFC 9112 §9.3): whatever the caller gave, its Connection fields are
# exactly `Connection: keep-alive`
law kept_conn:
  for +host: String
  for +hs: List<&2, Http.Header>
  {Http.fields.of(Http.FConn{},
      Http.request.fields.on("GET", "keep-alive", host, hs, 0n))
    == [Http.H{"Connection", "keep-alive"}] : List<&2, Http.Header>}

# LAW: its fields of every other name are those of the request on a
# connection of its own
law kept_others:
  for +f: Http.Field
  for +host: String
  for +hs: List<&2, Http.Header>
  for +e: {False{} == Http.field.same(f, Http.FConn{}) : Bool}
  {Http.fields.of(f, Http.request.fields.on("GET", "keep-alive", host, hs, 0n))
    == Http.fields.of(f, Http.request.fields("GET", host, hs, ""))
    : List<&2, Http.Header>}
