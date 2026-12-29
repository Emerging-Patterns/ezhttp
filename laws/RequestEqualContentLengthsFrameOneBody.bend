# For every request whose Content-Length values are all the same digits,
# the values agree (RFC 9112 §6.3): a repeated value adds nothing to the
# list it repeats. A request whose values agree and that sends no
# Transfer-Encoding is framed by what they say (`clen.read`,
# laws/RequestBodyNeverGuessed.bend), which is what the first says alone, and
# a body longer than that value is cut to it.
import Base
import ../src/http.bend as Http

# LAW (RFC 9112 §6.3): a value repeating the first changes nothing
law clen_agree_repeat:
  for +v: String
  for w: String
  for rest: List<&2, String>
  for e: {True{} == String.eq(w, v) : Bool}
  {Http.clen.agree(v <> w <> rest) == Http.clen.agree(v <> rest) : Bool}

# LAW (RFC 9112 §6.3): agreeing values say what the first one does
law clen_read_first:
  for +v: String
  for rest: List<&2, String>
  {Http.clen.read(v <> rest) == Http.clen.value(Http.digits.read(v))
    : Http.Length}

# LAW (RFC 9112 §6.3): agreeing values frame the body
law ask_equal_content_lengths:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for +lens: List<&2, String>
  for body: String
  for ea: {True{} == Http.clen.agree(lens) : Bool}
  {Http.ask.frame(method, target, hs, Http.NoCoding{}, lens, body)
    == Http.ask.len(method, target, hs, Http.clen.read(lens), body)
    : Http.Request}

# LAW (RFC 9112 §6.3): a body longer than Content-Length is cut to it
law ask_clen_takes_prefix:
  for +method: String
  for +target: String
  for hs: List<&2, Http.Header>
  for +n: Nat
  for +body: String
  for e: {False{} == Nat.is_lt(Http.octs.len(body), n) : Bool}
  {Http.ask.clen(method, target, hs, n, body)
    == Http.Request{method, target, hs, Http.octs.take(body, n)}
    : Http.Request}
