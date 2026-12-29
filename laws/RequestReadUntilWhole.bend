# For every request, however its octets are split over the server's receives,
# the request the handler gets is the one all of its octets make. The server
# keeps where the request stands (`step.wait.of` of the text so far). For all
# texts `a` and `b` that state advanced by `b` is the state for `a ++ b`; once
# it says nothing more is needed (`step.wait.done`), no text after `a` changes
# how `a` is read, the request and its body alike or the reason it is bad;
# and while it asks for more, `a` is not a request yet: it reads as bad, or it
# is a chunked one whose trailer section has not ended (RFC 9112 §7.1.2). So
# the server neither answers a request that is still arriving nor waits for
# more than its head frames: the chunks up to the last one, the octets its
# Content-Length names, or nothing. A head that is refused, for its framing
# fields or for what laws/RequestLinesNotMisread.bend says, is answered at
# once: it says of no text where the body would end.
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ./defs/RequestsArriving.bend as Arr

# LAW: the state for a text, advanced by more text, is the state for the two
# together
law wait_more:
  for +a: String
  for +b: String
  {Step.step.wait.more(Step.step.wait.of(a), b) == Step.step.wait.of(a ++ b)
    : Step.Wait}

# LAW (RFC 9112 §6.3): once nothing more is needed, no more text changes how
# the request is read
law wait_final:
  for +a: String
  for +b: String
  for +e: {True{} == Step.step.wait.done(Step.step.wait.of(a)) : Bool}
  {Http.ask(a ++ b) == Http.ask(a) : Http.Request}

# LAW (RFC 9112 §6.3): while more is needed, the text is not a whole request
law wait_open:
  for +a: String
  for +e: {False{} == Step.step.wait.done(Step.step.wait.of(a)) : Bool}
  {Bool.or(Arr.bad(Http.ask(a)), Arr.trailing(a)) == True{} : Bool}

# --- a head that is refused waits for no body ---

# LAW (RFC 9112 §2.2, §3.2, §5.1, §5.2, §6.1): a head that is refused whatever
# its body
law refused_head:
  for +raw: String
  for +before: String
  for +after: String
  for +why: String
  for e: {Some{why} == Http.head.fault(before) : Maybe<&2, String>}
  {Step.step.wait.done(Step.step.wait.at(raw, Http.Cut{before, after}))
    == True{} : Bool}

# --- nor do framing fields that are refused ---

# LAW (RFC 9112 §6.3 item 4): a last transfer coding other than chunked
law refused_coding:
  for +lens: List<&2, String>
  for +body: String
  {Step.step.settled(Http.hear.body(Step.step.frame(Http.OtherCoding{}, lens),
    body)) == True{} : Bool}

# LAW (RFC 9112 §6.3 item 5): Content-Length values that disagree
law refused_disagree:
  for te: Http.Coding
  for +lens: List<&2, String>
  for +body: String
  for e: {False{} == Http.clen.agree(lens) : Bool}
  {Step.step.settled(Http.hear.body(Step.step.frame(te, lens), body))
    == True{} : Bool}

# LAW (RFC 9112 §6.3 item 5): a Content-Length that is not a number
law refused_unread:
  for +lens: List<&2, String>
  for +body: String
  for ea: {True{} == Http.clen.agree(lens) : Bool}
  for er: {Http.BadLength{} == Http.clen.read(lens) : Http.Length}
  {Step.step.settled(Http.hear.body(Step.step.frame(Http.NoCoding{}, lens),
    body)) == True{} : Bool}

# LAW (RFC 9112 §6.3 item 3): a Content-Length beside a chunked body
law refused_clash:
  for +lens: List<&2, String>
  for +body: String
  for ea: {True{} == Http.clen.agree(lens) : Bool}
  for ep: {True{} == Http.clen.any(lens) : Bool}
  {Step.step.settled(Http.hear.body(Step.step.frame(Http.ByChunks{}, lens),
    body)) == True{} : Bool}
