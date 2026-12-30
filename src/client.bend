# ezhttp/src/client: what a client function answers, and what is read off it.
# No effects: those are fetch.bend's, so that a law, and a program's own
# proofs, can import this module (laws/ClientAnswersWhatItHeard.bend).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./http.bend as Http
import ./wirespec.bend as Spec
import ./redirect.bend as Redirect
import ./auth.bend as Auth
import ./qs.bend as Qs
import ./packed.bend as Packed

# structured client result: transport/parse error, or an HTTP response: its
# status, its header fields and reason phrase as text (decoded from the
# octets received as UTF-8, laws/OctetsDecodeAsUtf8.bend,
# laws/ReasonPhraseFromFinalHead.bend), and its body's octets as they
# arrived, packed (`client.text` decodes them when asked)
type Response is Type:
  Err{why: String}
  Response{status: U32, headers: List<&2, Http.Header>, reason: String,
    bytes: Bytes.Bytes}

# a body's octets decoded as UTF-8 (laws/OctetsDecodeAsUtf8.bend)
def client.text(b: Bytes.Bytes) -> String:
  Qs.octets.text(Bytes.to_string(b))

# a response read off its octets as a client Response, its head's octet text
# decoded
def from.got(g: Packed.Got) -> Response:
  match g:
    case Packed.Torn{why}:
      Err{why}
    case Packed.Got{status, headers, reason, _keep, body}:
      Response{status, Qs.octets.headers(headers), Qs.octets.text(reason), body}

# the next hop after a response (redirect.bend), and the response; a failed
# exchange stops
def client.hop(left: Nat, url: String, r: Response) -> Redirect.Hop & Response:
  match r:
    case Err{why}:
      (Redirect.Stop{}, Err{why})
    case Response{+status, +headers, reason, bytes}:
      (Redirect.redirect.plan(left, url, status, headers),
        Response{status, headers, reason, bytes})

# whether a response is the failure of an exchange that ran out of time
def client.timed_out(r: Response) -> Bool:
  match r:
    case Err{why}:
      Spec.wire.timed_out(why)
    case Response{status, headers, reason, bytes}:
      False{}

# Authorization: Bearer … (auth.bend)
def client.bearer(token: String) -> Http.Header:
  Auth.auth.bearer(token)

# Authorization: Basic … (auth.bend; RFC 7617, RFC 4648 Base64)
def client.basic(user: String, password: String) -> Http.Header:
  Auth.auth.basic(user, password)
