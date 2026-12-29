# For every chunked body, a response is read exactly when the body's chunks,
# each of them whole with the CRLF after it, reach one of size 0, and a
# request likewise; in every other case the response is torn and the request
# is bad, with a reason. RFC 9112 §8: a chunked body is incomplete when the
# zero-sized chunk that ends it has not been received. A server that stops
# in the middle of a response closes the connection, so without this a
# caller would take what had arrived for the whole body. The trailer section
# after the last chunk is not needed.
#
# also rests on: laws/ChunkedBodyJoinsChunks.bend,
# laws/HeadPlannedBeforeBody.bend
import Base
import ../src/http.bend as Http
import ./defs/ChunksReachLast.bend as Last

# LAW (RFC 9112 §8): a response whose chunks reach the last one is its chunks
# joined
law response_whole:
  for st: U32
  for hs: List<&2, Http.Header>
  for +body: String
  for e: {True{} == Last.whole(body) : Bool}
  {Http.parse.chunks(st, hs, body) == Http.Reply{st, hs, Http.dechunk(body)}
    : Http.Reply}

# LAW (RFC 9112 §8): a response whose chunks do not is torn
law response_cut:
  for st: U32
  for hs: List<&2, Http.Header>
  for +body: String
  for e: {False{} == Last.whole(body) : Bool}
  exs why: String
  {Http.parse.chunks(st, hs, body) == Http.Torn{why} : Http.Reply}

# LAW (RFC 9112 §8): a request whose chunks reach the last one has its chunks
# joined for a body
law request_whole:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for +body: String
  for e: {True{} == Last.whole(body) : Bool}
  {Http.ask.chunks(method, target, hs, body)
    == Http.Request{method, target, hs, Http.dechunk(body)} : Http.Request}

# LAW (RFC 9112 §8): a request whose chunks do not is bad
law request_cut:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for +body: String
  for e: {False{} == Last.whole(body) : Bool}
  exs why: String
  {Http.ask.chunks(method, target, hs, body) == Http.Bad{why} : Http.Request}
