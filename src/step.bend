# ezhttp/src/step: what the server decides for one connection, kept pure so
# a law can state it. server.bend runs the effects and asks this module what
# each outcome means; it decides nothing itself.
import Base
import ./http.bend as Http
import ./qs.bend as Qs

# what a request asks of the server: answer it now, or call the handler
type Step is Data:
  Answer{reply: Http.Reply}
  Call{req: Http.Request}

# an effect's outcome on one connection: the value, or the line to log for
# a connection that is lost
type Got<-A: Type> is Type:
  Kept{value: A}
  Dropped{line: String}

# a request received as octets, as text: its method, target, header names
# and values and body each decoded as UTF-8
# (laws/HandlerGetsRequestText.bend); a bad one keeps its reason
def step.text(req: Http.Request) -> Http.Request:
  match req:
    case Http.Bad{why}:
      Http.Bad{why}
    case Http.Request{method, target, headers, body}:
      Http.Request{Qs.octets.text(method), Qs.octets.text(target),
        Qs.octets.headers(headers), Qs.octets.text(body)}

# a bad request is answered 400 with its reason and never reaches the
# handler; a good one goes to the handler as it was parsed
def step.of(req: Http.Request) -> Step:
  match req:
    case Http.Bad{why}:
      Answer{Http.Reply{400, [], why}}
    case Http.Request{method, target, headers, body}:
      Call{Http.Request{method, target, headers, body}}

# the line logged for a failed effect: `ezhttp: <phase>: <why>`
def step.line(phase: String, why: String) -> String:
  "ezhttp: " ++ phase ++ ": " ++ why

# a failed accept or recv loses the connection instead of ending the server
def step.got(
  -A: Type,
  phase: String,
  res: Result<&1, &1, U32 & String, A>
) -> Got<A>:
  match res:
    case Fail{(code, why)}:
      Dropped{step.line(phase, why)}
    case Done{value}:
      Kept{value}

# a failed send loses the connection too; the bytes it did not send are dropped
def step.sent(
  res: Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>
) -> Got<Unit>:
  match res:
    case Fail{((code, why), left)}:
      Dropped{step.line("write", why)}
    case Done{value}:
      Kept{value}

# --- the replies and the handler's request ---
# laws/BareRepliesWriteHeadOnly.bend,
# laws/WithServesGetOctetsAndContext.bend

# whether a reply is written with its head only: a reply to HEAD, or a 204
# or 304 (RFC 9110 §9.3.2, §15.3.5, §15.4.5)
def step.bare(+method: String, +status: U32) -> Bool:
  Bool.or(String.eq(method, "HEAD"), Http.status.nocontent(status))

# the body octets of a request, as they arrived; none for a bad one
def step.octets(req: Http.Request) -> String:
  match req:
    case Http.Bad{why}:
      ""
    case Http.Request{method, target, headers, body}:
      body

# what an accept with a deadline brought: a connection, nothing before the
# deadline, or a lost accept with its line
# (laws/FailedEffectsLoseConnection.bend)
type Accept<-A: Type> is Type:
  Took{value: A}
  Idle{}
  Missed{line: String}

# what the accept loops hand each fork: the slots a concurrency limit
# allows and whether there is one (`limited`), and the channel a fork says
# it is done on and whether a loop waits for it (`tracked`)
type Pool is Data:
  Pool{slots: Chan(Unit), limited: Bool, done: Chan(Unit), tracked: Bool}

# the pool of a serve of at most `max` connections at once: limited unless
# `max` is 0, its forks joined on `done` (laws/MaxZeroIsNoLimit.bend)
def step.pool(
  slots: Chan(Unit),
  +max: U32,
  done: Chan(Unit),
  tracked: Bool
) -> Pool:
  Pool{slots, U32.is_ne(max, 0), done, tracked}

# whether a pool's forks take a slot
def step.pool.limited(pool: Pool) -> Bool:
  Pool{slots, limited, done, tracked} = pool
  limited

# the channel a pool's forks say they are done on
def step.pool.done(pool: Pool) -> Chan(Unit):
  Pool{slots, limited, done, tracked} = pool
  done

# a failed accept once it is known whether its deadline passed
def step.missed(-A: Type, +why: String, late: Bool) -> Accept<A>:
  match late:
    case True{}:
      Idle{}
    case False{}:
      Missed{step.line("accept", why)}

# an accept's outcome: ETIMEDOUT (110) is a deadline that passed
def step.accepted(
  -A: Type,
  res: Result<&1, &1, U32 & String, A>
) -> Accept<A>:
  match res:
    case Fail{(+code, why)}:
      step.missed(A, why, U32.is_eq(code, 110))
    case Done{value}:
      Took{value}

# --- when a request has all arrived (laws/RequestReadUntilWhole.bend) ---

# a request's body by its Content-Length: none without one, and nothing to
# wait for when it does not read, as the request is bad
def step.frame.len(l: Http.Length) -> Http.Frame:
  match l:
    case Http.NoLength{}:
      Http.Bare{}
    case Http.Length{n}:
      Http.Sized{n}
    case Http.BadLength{}:
      Http.Bare{}

# a request that is not chunked: bad when Transfer-Encoding names some other
# coding, so there is nothing to wait for
def step.frame.plain(l: Http.Length, plain: Bool) -> Http.Frame:
  match plain:
    case False{}:
      Http.Bare{}
    case True{}:
      step.frame.len(l)

# a chunked request: bad when it sends a Content-Length too
def step.frame.clash(present: Bool) -> Http.Frame:
  match present:
    case True{}:
      Http.Bare{}
    case False{}:
      Http.Chunked{}

# chunked framing, or Content-Length, or no body
def step.frame.te(
  te: String,
  +lens: List<&2, String>,
  chunked: Bool
) -> Http.Frame:
  match chunked:
    case False{}:
      step.frame.plain(Http.clen.read(lens), String.is_empty(te))
    case True{}:
      step.frame.clash(Http.clen.any(lens))

# a request whose Content-Length values disagree is bad
def step.frame.agree(
  +te: String,
  +lens: List<&2, String>,
  ok: Bool
) -> Http.Frame:
  match ok:
    case False{}:
      Http.Bare{}
    case True{}:
      step.frame.te(te, lens,
        String.contains(String.to_lower(te), "chunked"))

# how a request's body is framed, decided as Http.ask decides it; a request
# that is bad by its head alone waits for no body
def step.frame(te: String, +lens: List<&2, String>) -> Http.Frame:
  step.frame.agree(te, lens, Http.clen.agree(lens))

# where a request stands: its head has not ended, or how much of its body
# has arrived
type Wait is Data:
  Head{raw: String}
  Body{body: Http.Hear}

# a request's text, once it is known whether its head has ended
def step.wait.at(raw: String, c: Http.Cut) -> Wait:
  match c:
    case Http.NoCut{}:
      Head{raw}
    case Http.Cut{before, after}:
      +ls = String.lines(before)
      Body{Http.hear.body(step.frame(Http.head.go(ls, "transfer-encoding"),
        Http.head.values(ls, "content-length")), after)}

# where a request stands, read from all the text received so far
def step.wait.of(+raw: String) -> Wait:
  step.wait.at(raw, Http.divide(raw, "\r\n\r\n"))

# where a request stands once more text, b, has arrived
def step.wait.more(w: Wait, +b: String) -> Wait:
  match w:
    case Head{raw}:
      step.wait.of(raw ++ b)
    case Body{h}:
      Body{Http.hear.more(h, b)}

# whether the text at the end of a chunk's data is something other than its
# CRLF
def step.torn.at(rest: String) -> Bool:
  match rest:
    case SNil{}:
      False{}
    case SCon{+a, t}:
      match t:
        case SNil{}:
          False{}
        case SCon{+b, +u}:
          Bool.not(String.starts_with(SCon{a, SCon{b, u}}, "\r\n"))

# whether a chunked body can never be whole: a chunk ran past its size
def step.torn.walk(w: Http.Walk) -> Bool:
  match w:
    case Http.Ended{}:
      False{}
    case Http.Hold{fuel, rest}:
      False{}
    case Http.Owed{fuel, owed}:
      False{}
    case Http.Tail{fuel, left, rest}:
      step.torn.at(rest)

# whether a chunked body's walk is over: ended, or torn
def step.over(+w: Http.Walk) -> Bool:
  Bool.or(Http.walk.done(w), step.torn.walk(w))

# whether a body is one that nothing more will change
def step.settled(h: Http.Hear) -> Bool:
  match h:
    case Http.Heads{fuel, asked, raw}:
      False{}
    case Http.Whole{}:
      True{}
    case Http.Never{}:
      False{}
    case Http.Count{n, have}:
      Nat.is_ge(have, n)
    case Http.Walking{+w}:
      step.over(w)

# whether the server has all it needs of a request: nothing that arrives
# after this changes how it is read
def step.wait.done(w: Wait) -> Bool:
  match w:
    case Head{raw}:
      False{}
    case Body{h}:
      step.settled(h)
