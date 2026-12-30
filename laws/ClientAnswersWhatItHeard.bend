# What a client function answers is decided without the network, in
# src/client.bend: a response read off its octets (`packed.reply`) is
# `Response` with its status, its header fields and reason phrase as text
# (laws/OctetsDecodeAsUtf8.bend) and its body's octets untouched, and one that
# was torn is `Err` with why. `http.timed_out` is true of every exchange that
# ran out of time (laws/TimeoutsReadAsTimedOut.bend) and false of every
# response, whatever is in it. A redirect's next hop is
# src/redirect.bend's to plan, from the response's status and header fields,
# and the response itself is kept as it was; a failed exchange has no next hop.
#
# So src/client.bend reaches no socket (those are in src/fetch.bend), and a
# program's own proofs can import it: what is done with a `Response` can be
# proven.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/client.bend as Client
import ../src/http.bend as Http
import ../src/packed.bend as Packed
import ../src/qs.bend as Qs
import ../src/redirect.bend as Redirect
import ../src/wirespec.bend as Spec

# LAW: a response is answered with its head as text and its body's octets
law answer_heard:
  for status: U32
  for headers: List<&2, Http.Header>
  for reason: String
  for keep: Bool
  for -body: Bytes.Bytes
  {Client.from.got(Packed.Got{status, headers, reason, keep, body})
    == Client.Response{status, Qs.octets.headers(headers),
      Qs.octets.text(reason), body} : Client.Response}

# LAW: a body's text is its octets decoded
law body_decoded:
  for -body: Bytes.Bytes
  {Client.client.text(body) == Qs.octets.text(Bytes.to_string(body)) : String}

# LAW: a torn response is answered with why
law answer_torn:
  for why: String
  {Client.from.got(Packed.Torn{why}) == Client.Err{why} : Client.Response}

# LAW: an exchange that ran out of time is told from the others
law timed_out_late:
  for why: String
  {Client.client.timed_out(Client.Err{Spec.wire.why(Some{28}, why)}) == True{}
    : Bool}

# LAW: a response never is one that ran out of time
law timed_out_heard:
  for status: U32
  for headers: List<&2, Http.Header>
  for reason: String
  for -body: Bytes.Bytes
  {Client.client.timed_out(Client.Response{status, headers, reason, body})
    == False{} : Bool}

# LAW: the next hop is planned from the response, which is kept as it was
law hop_heard:
  for +left: Nat
  for +url: String
  for +status: U32
  for +headers: List<&2, Http.Header>
  for reason: String
  for -body: Bytes.Bytes
  {Client.client.hop(left, url, Client.Response{status, headers, reason, body})
    == (Redirect.redirect.plan(left, url, status, headers),
      Client.Response{status, headers, reason, body})
      : Redirect.Hop & Client.Response}

# LAW: a failed exchange has no next hop
law hop_failed:
  for left: Nat
  for url: String
  for why: String
  {Client.client.hop(left, url, Client.Err{why})
    == (Redirect.Stop{}, Client.Err{why}) : Redirect.Hop & Client.Response}
