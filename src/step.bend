# ezhttp/src/step: what the server decides for one connection, kept pure so
# a law can state it. server.bend runs the effects and asks this module what
# each outcome means; it decides nothing itself.
import Base
import ./http.bend as Http
import ./next.bend as Next
import ./qs.bend as Qs
import ./wirespec.bend as Spec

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

# step.text, with nothing built again for the parts that are ASCII, which a
# server uses (laws/AsciiTextNotDecodedAgain.bend)
def step.text.quick(req: Http.Request) -> Http.Request:
  match req:
    case Http.Bad{why}:
      Http.Bad{why}
    case Http.Request{method, target, headers, body}:
      Http.Request{Qs.octets.text.quick(method), Qs.octets.text.quick(target),
        Qs.octets.headers.quick(headers), Qs.octets.text.quick(body)}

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

# --- a client that knows no chunks (laws/StreamedRepliesAreChunked.bend) ---

# what of a request its reply depends on: the method, and whether the client
# speaks HTTP/1.0 (`old`)
type Client is Data:
  Client{method: String, old: Bool}

# whether the client speaks HTTP/1.0
def step.client.old(c: Client) -> Bool:
  Client{method, old} = c
  old

# the method, which shapes every reply
def step.client.method(c: Client) -> String:
  Client{method, old} = c
  method

# whether the client of a head with these lines is one
def step.old(ls: List<&2, String>) -> Bool:
  String.eq(Http.version.of(Http.first(ls)), "HTTP/1.0")

# the same, of a text divided at the end of its first line
def step.old.cut(c: Http.Cut) -> Bool:
  match c:
    case Http.NoCut{}:
      False{}
    case Http.Cut{line, rest}:
      step.old([line])

# the same, of all the text of a request: only its first line is read
def step.old.text(+raw: String) -> Bool:
  step.old.cut(Http.divide(Http.head.open(raw), "\r\n"))

# --- the fields the server writes of a handler's (laws/ReplyHasOneLength.bend) ---

# this field before the rest, unless it is one of those
def step.own.at(
  drop: Bool,
  h: Http.Header,
  rest: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match drop:
    case True{}:
      rest
    case False{}:
      h <> rest

# a reply's fields without those that say where it ends: the server says that
def step.own(headers: List<&2, Http.Header>) -> List<&2, Http.Header>:
  match headers:
    case []:
      []
    case Http.H{+name, value} <> t:
      step.own.at(Next.next.lengthy(Http.blanks.skip(name)),
        Http.H{name, value}, step.own(t))

# `step.own` of fields of which `next.says` has been asked: only when one of
# them says something of the length is there anything to leave out, so an
# ordinary reply's fields are walked once (laws/ReplyHasOneLength.bend)
def step.own.if(
  said: Bool,
  headers: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match said:
    case True{}:
      step.own(headers)
    case False{}:
      headers

# the head of a streamed reply. To an HTTP/1.0 client it has no
# Transfer-Encoding (RFC 9112 §6.1): the body's octets follow as they are, and
# the close ends them
def step.stream.head(
  old: Bool,
  on: Bool,
  +status: U32,
  headers: List<&2, Http.Header>
) -> String:
  match old:
    case True{}:
      "HTTP/1.1 " ++ U32.show(status) ++ " " ++ Http.reason(status) ++ "\r\n"
        ++ Http.conn.line(on)
        ++ Http.headers.lines(Http.headers.flat(headers))
        ++ "\r\n"
    case False{}:
      Http.respond.stream.with(on, status, headers)

# what a server writes for that head, given a handler's fields
def step.stream.sent(
  old: Bool,
  on: Bool,
  status: U32,
  headers: List<&2, Http.Header>
) -> String:
  step.stream.head(old, on, status, step.own(headers))

# an HTTP/1.0 client's chunk of n octets: nothing goes before it
def step.chunk.plain(empty: Bool) -> Http.Chunk:
  match empty:
    case True{}:
      Http.NoChunk{}
    case False{}:
      Http.Chunk{""}

# how a chunk of n octets is framed for a client
def step.chunk.frame(old: Bool, +n: U32) -> Http.Chunk:
  match old:
    case True{}:
      step.chunk.plain(U32.is_eq(n, 0))
    case False{}:
      Http.chunk.frame(n)

# what goes after a chunk's octets
def step.chunk.after(old: Bool) -> String:
  match old:
    case True{}:
      ""
    case False{}:
      "\r\n"

# what ends the body, or none when the close alone does
def step.chunk.last(old: Bool) -> Maybe<&2, String>:
  match old:
    case True{}:
      None{}
    case False{}:
      Some{Http.chunk.end()}

# --- the replies and the handler's request ---
# laws/BareRepliesWriteHeadOnly.bend,
# laws/WithServesGetOctetsAndContext.bend

# whether a reply is written with its head only: a reply to HEAD, or a 204
# or 304 (RFC 9110 §9.3.2, §15.3.5, §15.4.5)
def step.bare(+method: String, +status: U32) -> Bool:
  Bool.or(String.eq(method, "HEAD"), Http.status.nocontent(status))

# how a reply is written: whole; its head alone, saying no length; or its head
# alone, saying how long the body it leaves out is
type Shape is Data:
  Whole{}
  Bare{}
  Counted{}

# the shape, once it is known whether the method is HEAD and the status one
# that has no body
def step.shape.of(head: Bool, none: Bool) -> Shape:
  match head none:
    case _ True{}:
      Bare{}
    case True{} False{}:
      Counted{}
    case False{} False{}:
      Whole{}

# the shape of the reply to `method`: a reply to HEAD whose GET would have a
# body counts it (RFC 9110 §9.3.2; laws/HeadSaysTheLength.bend)
def step.shape(method: String, status: U32) -> Shape:
  step.shape.of(String.eq(method, "HEAD"), Http.status.nocontent(status))

# whether a shape writes no body, which is `step.bare`'s answer
def step.shape.bare(s: Shape) -> Bool:
  match s:
    case Whole{}:
      False{}
    case Bare{}:
      True{}
    case Counted{}:
      True{}

# whether a text is digits
def step.digits(txt: String) -> Bool:
  match txt:
    case SNil{}:
      True{}
    case SCon{c, t}:
      Bool.and(Char.is_digit(c), step.digits(t))

# whether every value is this one
def step.same(values: List<&2, String>, +first: String) -> Bool:
  match values:
    case []:
      True{}
    case v <> t:
      Bool.and(String.eq(Http.blanks.trim(v), first), step.same(t, first))

# the length field of a number, when it may be said
def step.stated.one(ok: Bool, length: String) -> List<&2, Http.Header>:
  match ok:
    case True{}:
      [Http.H{"Content-Length", length}]
    case False{}:
      []

# of the values a reply's fields give its length: one field, when they all are
# the same plain number
def step.stated.of(values: List<&2, String>) -> List<&2, Http.Header>:
  match values:
    case []:
      []
    case v <> t:
      +first = Http.blanks.trim(v)
      step.stated.one(Bool.and(Bool.not(String.is_empty(first)),
        Bool.and(step.digits(first), step.same(t, first))), first)

# the length a reply's own fields say, for a head that stands for a body the
# server does not have
def step.stated(headers: List<&2, Http.Header>) -> List<&2, Http.Header>:
  step.stated.of(Next.next.values(headers, "content-length"))

# a head with no body, which says the length the reply's own fields say
def step.stated.head(
  on: Bool,
  status: U32,
  +headers: List<&2, Http.Header>
) -> String:
  Http.respond.head.with.quick(on, status,
    List.append(&2, Http.Header, step.own(headers), step.stated(headers)), 0n,
    True{}, "")

# the head for a HEAD whose GET would have `n` octets: the server's count, or
# with none to count what the reply says itself
def step.counted.head(
  on: Bool,
  status: U32,
  headers: List<&2, Http.Header>,
  n: Nat,
  empty: Bool
) -> String:
  match empty:
    case True{}:
      step.stated.head(on, status, headers)
    case False{}:
      Http.respond.head.with.quick(on, status, step.own(headers), n, False{},
        "")

# the head of a 204 or a 304: a 304 may say the length of what was not
# modified, a 204 none (RFC 9110 §8.6)
def step.nocontent.head(
  +on: Bool,
  status: U32,
  headers: List<&2, Http.Header>,
  unchanged: Bool
) -> String:
  match unchanged:
    case True{}:
      step.stated.head(on, status, headers)
    case False{}:
      Http.respond.head.with.quick(on, status, step.own(headers), 0n,
        Http.respond.unsaid(on, True{}, 0n), "")

# the head of a bare reply whose body would have `n` octets
def step.bare.head(
  on: Bool,
  s: Shape,
  +status: U32,
  headers: List<&2, Http.Header>,
  +n: Nat
) -> String:
  match s:
    case Counted{}:
      step.counted.head(on, status, headers, n, Nat.is_eq(n, 0n))
    case _:
      step.nocontent.head(on, status, headers, U32.is_eq(status, 304))

# the head of an octets reply of `n` octets that is written whole
def step.octets.head.said(
  on: Bool,
  status: U32,
  headers: List<&2, Http.Header>,
  n: Nat,
  said: Bool
) -> String:
  Http.respond.head.for(on, False{}, status, step.own.if(said, headers), n)

# the same, asking
def step.octets.head(
  on: Bool,
  status: U32,
  +headers: List<&2, Http.Header>,
  n: Nat
) -> String:
  step.octets.head.said(on, status, headers, n, Next.next.says(headers))

# what the server writes of a text reply of a shape: the reply, or its head
# alone (laws/ReplyHeadWrittenOnce.bend)
def step.text.sent.said(
  on: Bool,
  s: Shape,
  status: U32,
  headers: List<&2, Http.Header>,
  body: String,
  said: Bool
) -> String:
  match s:
    case Whole{}:
      Http.respond.for.quick(on, False{}, status, step.own.if(said, headers),
        body)
    case Bare{}:
      step.bare.head(on, Bare{}, status, headers, 0n)
    case Counted{}:
      step.bare.head(on, Counted{}, status, headers, Http.utf8.len(body))

# the same, asking
def step.text.sent(
  on: Bool,
  s: Shape,
  status: U32,
  +headers: List<&2, Http.Header>,
  body: String
) -> String:
  step.text.sent.said(on, s, status, headers, body, Next.next.says(headers))

# what the server writes of a reply of its own, after which it closes
def step.answer.sent(method: String, reply: Http.Reply) -> String:
  match reply:
    case Http.Torn{why}:
      Http.respond.of(Http.reply.for(method, Http.Torn{why}))
    case Http.Reply{+status, headers, body}:
      step.text.sent(False{}, step.shape(method, status), status, headers, body)

# --- the method of a refused request (laws/RefusedHeadHasNoBody.bend) ---

# the method of a request line, "" for a line that is none
def step.method.line(ok: Bool, words: List<&2, String>) -> String:
  match ok:
    case True{}:
      Http.first(words)
    case False{}:
      ""

# the same, of the line
def step.method.said(+line: String) -> String:
  step.method.line(Http.line.ok(line), String.split(line, ' '))

# the same, of a text divided at the end of its first line
def step.method.cut(c: Http.Cut) -> String:
  match c:
    case Http.NoCut{}:
      ""
    case Http.Cut{line, _rest}:
      step.method.said(line)

# the method the request line of a text says, when all of the line is there
def step.method.text(+text: String) -> String:
  step.method.cut(Http.divide(Http.head.open(text), "\r\n"))

# the line at the front of a text, once its next character is known to end it
# or not; `before` is what has been passed, the last character first
def step.method.on(
  end: Bool,
  c: Char,
  before: String,
  rest: String -> String
) -> String:
  match end:
    case True{}:
      Http.rev.onto(before, "")
    case False{}:
      rest(SCon{c, before})

# the first line of a text, walked no further than its end: a JavaScript build
# runs out of stack splitting all of a long text into lines
def step.method.first(s: String, before: String) -> String:
  match s:
    case SNil{}:
      Http.rev.onto(before, "")
    case SCon{+c, t}:
      step.method.on(Char.is_eq(c, '\n'), c, before,
        b => step.method.first(t, b))

# the method the first line of a text says, of a request nothing more of which
# is to come, or of its head: the line ends there if nowhere before
def step.method.ended(+text: String) -> String:
  step.method.said(step.method.first(Http.head.open(text), ""))

# the method of a request, one that did not parse by the text it was in
def step.method.asked(req: Http.Request, text: String) -> String:
  match req:
    case Http.Bad{_why}:
      step.method.ended(text)
    case Http.Request{method, _target, _headers, _body}:
      method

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

# how long, in ms, a connection may be idle: from a reply until the next
# request begins
def step.idle.most() -> Nat:
  75000n

# what the accept loops hand each fork: the slots a concurrency limit
# allows and whether there is one (`limited`), and the channel a fork says
# it is done on and whether a loop waits for it (`tracked`), how long a
# client gets, in ms (`wait`, 0: no limit), a channel that is open for as
# long as the loop accepts connections, and the most octets a request's body
# may have (`most`, 0: no limit)
type Pool is Data:
  Pool{slots: Chan(Unit), limited: Bool, done: Chan(Unit), tracked: Bool,
    wait: Nat, open: Chan(Unit), most: Nat, idle: Nat}

# the pool of a serve of at most `max` connections at once: limited unless
# `max` is 0, its forks joined on `done` (laws/MaxZeroIsNoLimit.bend)
def step.pool(
  slots: Chan(Unit),
  +max: U32,
  done: Chan(Unit),
  tracked: Bool,
  wait: U32,
  open: Chan(Unit)
) -> Pool:
  Pool{slots, U32.is_ne(max, 0), done, tracked, U32.to_nat(wait), open, 0n,
    step.idle.most()}

# the same pool with a limit on bodies (laws/OversizedBodiesAreRefused.bend)
def step.pool.within(pool: Pool, most: U32) -> Pool:
  Pool{slots, limited, done, tracked, wait, open, _none, idle} = pool
  Pool{slots, limited, done, tracked, wait, open, U32.to_nat(most), idle}

# the most octets a pool's forks take of a body (0: no limit)
def step.pool.most(pool: Pool) -> Nat:
  Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  most

# the pool of a connection that no loop of ours accepted: it takes no slot,
# nobody waits for it, and `open`, which its caller leaves open, stays so
# (laws/ConnectionsMakeRoom.bend)
def step.pool.alone(+open: Chan(Unit), wait: Nat) -> Pool:
  Pool{open, False{}, open, False{}, wait, open, 0n, step.idle.most()}

# whether a pool's forks take a slot
def step.pool.limited(pool: Pool) -> Bool:
  Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  limited

# the channel a pool's forks say they are done on
def step.pool.done(pool: Pool) -> Chan(Unit):
  Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  done

# how long a pool's forks give a client, in ms (0: no limit)
def step.pool.wait(pool: Pool) -> Nat:
  Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  wait

# the channel that is open for as long as a pool's loop accepts connections
def step.pool.open(pool: Pool) -> Chan(Unit):
  Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  open

# whether an idle connection may be asked to end before its time is over: a
# slot may be wanted, or the loop may be waiting for it
def step.pool.asks(pool: Pool) -> Bool:
  Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  Bool.or(limited, tracked)

# how long a pool's forks keep an idle connection, in ms
def step.pool.idle(pool: Pool) -> Nat:
  Pool{slots, limited, done, tracked, wait, open, most, idle} = pool
  idle

# an idle time no longer than a receive takes
def step.idle.cut(+ms: U32) -> U32:
  Bool.pick(U32, U32.is_le(ms, 2147483647), ms, 2147483647)

# the same pool with the idle time a program named
# (laws/IdleConnectionIsClosed.bend)
def step.pool.idling(pool: Pool, ms: U32) -> Pool:
  Pool{slots, limited, done, tracked, wait, open, most, _old} = pool
  Pool{slots, limited, done, tracked, wait, open, most,
    U32.to_nat(step.idle.cut(ms))}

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

# a chunked request: bad when it sends a Content-Length too
def step.frame.clash(present: Bool) -> Http.Frame:
  match present:
    case True{}:
      Http.Bare{}
    case False{}:
      Http.Chunked{}

# chunked framing, or Content-Length, or no body; bad when the last coding is
# another, so there is nothing to wait for
def step.frame.te(te: Http.Coding, +lens: List<&2, String>) -> Http.Frame:
  match te:
    case Http.NoCoding{}:
      step.frame.len(Http.clen.read(lens))
    case Http.ByChunks{}:
      step.frame.clash(Http.clen.any(lens))
    case Http.OtherCoding{}:
      Http.Bare{}

# a request whose Content-Length values disagree is bad
def step.frame.agree(
  te: Http.Coding,
  +lens: List<&2, String>,
  ok: Bool
) -> Http.Frame:
  match ok:
    case False{}:
      Http.Bare{}
    case True{}:
      step.frame.te(te, lens)

# how a request's body is framed, decided as Http.ask decides it; a request
# that is bad by its head alone waits for no body
def step.frame(te: Http.Coding, +lens: List<&2, String>) -> Http.Frame:
  step.frame.agree(te, lens, Http.clen.agree(lens))

# how a request's body is framed, given its head's lines and why it is refused
# for its head, if it is: then the server waits for no body
def step.frame.head(
  fault: Maybe<&2, String>,
  +ls: List<&2, String>
) -> Http.Frame:
  match fault:
    case Some{why}:
      Http.Bare{}
    case None{}:
      step.frame(Http.head.coding(Http.head.rest(ls)),
        Http.head.values(Http.head.rest(ls), "content-length"))

# the same, given the head's text too
def step.frame.lined(before: String, +ls: List<&2, String>) -> Http.Frame:
  step.frame.head(Http.head.fault.of(before, ls), ls)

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
    case Http.Cut{+before, after}:
      Body{Http.hear.body(step.frame.lined(before, String.lines(before)),
        after)}

# where a request stands, read from all the text received so far
def step.wait.of(+raw: String) -> Wait:
  step.wait.at(raw, Http.ask.open(Http.divide(raw, "\r\n\r\n")))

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

# --- how long a client gets (laws/ClientsGetBoundedTime.bend) ---

# how long, in ms, a request or a reply of so many octets may take: `wait`,
# and 2 ms more for each octet. A client that keeps up 500 octets a second is
# never cut off, however large the body; one that sends nothing, or an octet
# now and then, is cut off soon after `wait`.
def step.budget(wait: Nat, +octets: Nat) -> Nat:
  Nat.add(wait, Nat.add(octets, octets))

# the longest deadline bend-kit-wire's effects take, in ms: 2^31 - 1
def step.longest() -> Nat:
  2147483647n

# a deadline of the time left, within 1 ms and the longest one: a deadline of
# 0 would be none
def step.within(+longest: Nat, +left: Nat, far: Bool) -> Nat:
  match left far:
    case 0n _:
      1n
    case 1n+_l True{}:
      longest
    case 1n+l False{}:
      1n+l

# the deadline of the next receive, in ms, once `spent` ms have gone by and
# so many octets have arrived; 0, no deadline, when `wait` is 0
def step.recv.ms(+longest: Nat, wait: Nat, spent: Nat, octets: Nat) -> Nat:
  match wait:
    case 0n:
      0n
    case 1n+w:
      +left = Nat.sub(step.budget(1n+w, octets), spent)
      step.within(longest, left, Nat.is_lt(longest, left))

# the deadline of a send of so many octets, in ms; the longest when `wait` is
# 0, as bend-kit-wire's `send.words.deadline` takes no other for none
def step.send.ms(+longest: Nat, wait: Nat, octets: Nat) -> Nat:
  match wait:
    case 0n:
      longest
    case 1n+w:
      step.recv.ms(longest, 1n+w, 0n, octets)

# the most octets one send of a reply takes. A longer reply is sent in
# pieces, each with its own deadline, so that a client that stops reading is
# noticed however long the reply is.
def step.piece.most() -> Nat:
  65536n

# how many of the octets left go into the next send
def step.piece(+most: Nat, +left: Nat) -> Nat:
  Nat.min(left, most)

# how many are left after it
def step.piece.rest(+most: Nat, +left: Nat) -> Nat:
  Nat.sub(left, step.piece(most, left))

# how a request stands for time: how long it is given, when the server began
# to read it, on the clock of Base's `IO.now`, and the octets received
type Time is Data:
  Time{wait: Nat, since: Nat, octets: Nat}

# the time once so many octets more have arrived
def step.time.heard(t: Time, more: Nat) -> Time:
  Time{wait, since, octets} = t
  Time{wait, since, Nat.add(more, octets)}

# the time once more text has arrived
def step.time.more(t: Time, text: String) -> Time:
  step.time.heard(t, Http.octs.len(text))

# the deadline of the next receive, from what the clock says now
def step.time.ms(+longest: Nat, t: Time, now: Nat) -> Nat:
  Time{wait, since, octets} = t
  step.recv.ms(longest, wait, Nat.sub(now, since), octets)

# how long the client is given, in ms
def step.time.wait(t: Time) -> Nat:
  Time{wait, since, octets} = t
  wait

# how many octets of the request have arrived
def step.time.octets(t: Time) -> Nat:
  Time{wait, since, octets} = t
  octets

# whether any of the request has arrived
def step.time.any(t: Time) -> Bool:
  Time{wait, since, octets} = t
  Nat.is_lt(0n, octets)

# what the server heard of a request: all it needs, parsed, with what comes
# after it on its connection; a failure, whose line is logged; part of one
# when its time ran out, which is answered; a request too large to take, which
# is answered too; or that there is none, as an idle connection is over
type Heard is Data:
  Asked{req: Http.Request, next: Next.Next}
  Failed{line: String}
  Late{reply: Http.Reply}
  Refused{reply: Http.Reply}
  Over{}

# whether a request did not parse
def step.bad(req: Http.Request) -> Bool:
  match req:
    case Http.Bad{why}:
      True{}
    case Http.Request{method, target, headers, body}:
      False{}

# a request that was parsed, and what comes after it
def step.asked.of(
  +req: Http.Request,
  before: String,
  +ls: List<&2, String>,
  after: String
) -> Heard:
  Asked{req, Next.next.of(step.bad(req), before, ls, after)}

# a request divided into its head and everything after the blank line, once
# nothing more of it is to come
def step.asked.cut(c: Http.Cut) -> Heard:
  match c:
    case Http.NoCut{}:
      Asked{Http.ask.cut(Http.NoCut{}), Next.Ends{}}
    case Http.Cut{+before, +after}:
      +ls = String.lines(before)
      step.asked.of(Http.ask.lined(before, ls, after), before, ls, after)

# a request once nothing more of it is to come, and what comes after it
# (laws/RequestsTakenInTurn.bend)
def step.asked(raw: String) -> Heard:
  step.asked.cut(Http.ask.open(Http.divide(raw, "\r\n\r\n")))

# what was heard from a client that closed, once it is known whether it had
# sent nothing
def step.closed.of(raw: String, silent: Bool) -> Heard:
  match silent:
    case True{}:
      Over{}
    case False{}:
      step.asked(raw)

# what was heard from a client that closed, or whose receives ran out, with
# `raw` of its request there (laws/ClosedBeforeARequestIsNotAnswered.bend)
def step.closed(+raw: String) -> Heard:
  step.closed.of(raw, String.is_empty(raw))

# a failed receive once it is known whether part of a request ran out of time
def step.heard.of(why: String, late: Bool) -> Heard:
  match late:
    case True{}:
      Late{Http.Reply{408, [], "the request did not arrive in time"}}
    case False{}:
      Failed{step.line("read", why)}

# a failed receive: when its deadline passed (ETIMEDOUT, 110) with part of a
# request there, the client is told so (RFC 9110 §15.5.9); a client that has
# sent nothing asked for nothing, so its connection is closed
def step.heard(code: U32, why: String, t: Time) -> Heard:
  step.heard.of(why, Bool.and(U32.is_eq(code, 110), step.time.any(t)))

# --- how large a head may be (laws/OversizedHeadsAreRefused.bend) ---

# the most octets of a head, and of a line of a chunked body's framing
def step.head.most() -> Nat:
  65536n

# whether a head that ends `i` octets in is too large: with the 4 octets of its
# blank line it is over 65536 (laws/HeadSearchedInItsOctets.bend)
def step.head.past(i: Nat) -> Bool:
  Nat.is_lt(65532n, i)

# --- the smaller sizes of the JavaScript build
# (laws/JavaScriptHeadsAreSmaller.bend) ---

# whether a head that ends `i` octets in may be over one of them: with its
# blank line it is over 4096 octets
def step.narrow.asks(i: Nat) -> Bool:
  Nat.is_lt(4092n, i)

# the status for a line of more than 4096 octets
def step.narrow.line(long: Bool) -> Maybe<&2, U32>:
  match long:
    case True{}:
      Some{414}
    case False{}:
      None{}

# the status for a head of more than 8192 octets, else for its line
def step.narrow.sizes(big: Bool, line: Nat) -> Maybe<&2, U32>:
  match big:
    case True{}:
      Some{431}
    case False{}:
      step.narrow.line(Nat.is_lt(4096n, line))

# what a build refuses a head for: nothing unless it is narrow
def step.narrow(narrow: Bool, head: Nat, line: Nat) -> Maybe<&2, U32>:
  match narrow:
    case False{}:
      None{}
    case True{}:
      step.narrow.sizes(Nat.is_lt(8192n, head), line)

# what the reply to a head refused so says
def step.narrow.why(long: Bool) -> String:
  match long:
    case True{}:
      "the request line is over 4096 octets"
    case False{}:
      "the request head is over 8192 octets"

# the reply to a head refused so
def step.narrow.reply(+status: U32) -> Http.Reply:
  Http.Reply{status, [], step.narrow.why(U32.is_eq(status, 414))}

# the status of a request with a line that is too long, when it has one
def step.refuse.when(long: Bool) -> Maybe<&2, U32>:
  match long:
    case False{}:
      None{}
    case True{}:
      Some{431}

# whether the last chunk's size line, of `head` octets, and its trailer section
# are too long, the section divided at its blank line; `rest` is all from the
# size line on
def step.lines.trailer(+head: Nat, rest: String, c: Http.Cut) -> Bool:
  match c:
    case Http.NoCut{}:
      Http.octs.has(rest, step.head.most())
    case Http.Cut{before, after}:
      Nat.is_lt(step.head.most(),
        Nat.add(head, Nat.add(String.length(before), 4n)))

# the same, once it is known whether there are no trailer fields
def step.lines.last(
  +head: Nat,
  rest: String,
  +after: String,
  blank: Bool
) -> Bool:
  match blank:
    case True{}:
      Nat.is_lt(step.head.most(), Nat.add(head, 2n))
    case False{}:
      step.lines.trailer(head, rest, Http.divide(after, "\r\n\r\n"))

# past a chunk's data, when all of it is there
def step.lines.data(
  after: String,
  n: Nat,
  ready: Bool,
  go: String -> Bool
) -> Bool:
  match ready:
    case False{}:
      False{}
    case True{}:
      go(Http.octs.drop(after, Nat.add(n, 2n)))

# a chunk of n octets: the last one when n is 0
def step.lines.size(
  rest: String,
  head: Nat,
  +after: String,
  +n: Nat,
  zero: Bool,
  go: String -> Bool
) -> Bool:
  match zero:
    case True{}:
      step.lines.last(head, rest, after, String.starts_with(after, "\r\n"))
    case False{}:
      step.lines.data(after, n, Http.chunks.ready(after, n), go)

# a size line that is not hex ends the body, as the request is bad
def step.lines.hex(
  rest: String,
  +before: String,
  after: String,
  ok: Bool,
  go: String -> Bool
) -> Bool:
  match ok:
    case False{}:
      False{}
    case True{}:
      +n = Http.hexlen(before)
      step.lines.size(rest, Nat.add(String.length(before), 2n), after, n,
        Nat.is_eq(n, 0n), go)

# a size line that has ended, once it is known whether it is too long
def step.lines.head(
  rest: String,
  +before: String,
  after: String,
  long: Bool,
  go: String -> Bool
) -> Bool:
  match long:
    case True{}:
      True{}
    case False{}:
      step.lines.hex(rest, before, after,
        Http.hex.well(Http.chunks.token(before)), go)

# the size line at the front of a chunked body, ended or not
def step.lines.at(rest: String, c: Http.Cut, go: String -> Bool) -> Bool:
  match c:
    case Http.NoCut{}:
      Http.octs.has(rest, step.head.most())
    case Http.Cut{+before, after}:
      step.lines.head(rest, before, after,
        Nat.is_lt(65534n, String.length(before)), go)

# whether a line of a chunked body's framing is too long, walking its chunks
def step.lines.long(fuel: Nat, +rest: String) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+f:
      step.lines.at(rest, Http.divide(rest, "\r\n"), s => step.lines.long(f, s))

# --- how large a body may be (laws/OversizedBodiesAreRefused.bend) ---

# whether n octets are more than a body may have; 0 is no limit
def step.large(most: Nat, +n: Nat) -> Bool:
  match most:
    case 0n:
      False{}
    case 1n+m:
      Nat.is_lt(1n+m, n)

# the status of a body that is too large, when it is
def step.refuse.large(large: Bool) -> Maybe<&2, U32>:
  match large:
    case False{}:
      None{}
    case True{}:
      Some{413}

# the octets of what follows a head that are looked at: those the limit allows
def step.within.body(most: Nat, after: String) -> String:
  match most:
    case 0n:
      after
    case 1n+m:
      Http.octs.take(after, 1n+m)

# whether the chunked body in `text` has ended
def step.ended(+text: String) -> Bool:
  Http.chunks.ended(String.length(text), Http.divide(text, "\r\n"))

# the same, once it is known whether more than the limit has arrived
def step.unended.more(more: Bool, +within: String) -> Bool:
  match more:
    case False{}:
      False{}
    case True{}:
      Bool.not(step.ended(within))

# whether more octets than the limit have arrived of a chunked body and it has
# not ended within it
def step.unended(most: Nat, after: String, within: String) -> Bool:
  match most:
    case 0n:
      False{}
    case 1n+m:
      step.unended.more(Http.octs.has(after, 2n+m), within)

# why a chunked body is refused: a line of its framing, else its size
def step.over.framing(long: Bool, unended: Bool) -> Maybe<&2, U32>:
  match long:
    case True{}:
      Some{431}
    case False{}:
      step.refuse.large(unended)

# the same, of what arrived after the head
def step.over.chunks(+most: Nat, +after: String) -> Maybe<&2, U32>:
  +within = step.within.body(most, after)
  step.over.framing(step.lines.long(String.length(within), within),
    step.unended(most, after, within))

# why what follows a head that is not too long is refused, if it is
def step.over.body(most: Nat, f: Http.Frame, after: String) -> Maybe<&2, U32>:
  match f:
    case Http.Bare{}:
      None{}
    case Http.Sized{n}:
      step.refuse.large(step.large(most, n))
    case Http.Chunked{}:
      step.over.chunks(most, after)
    case Http.Closed{}:
      None{}

# the same, once it is known whether the head is too long
def step.over.ended(
  most: Nat,
  long: Bool,
  +before: String,
  after: String
) -> Maybe<&2, U32>:
  match long:
    case True{}:
      Some{431}
    case False{}:
      +b = Http.head.open(before)
      step.over.body(most, step.frame.lined(b, String.lines(b)), after)

# the same, of a text divided at its first blank line: the head is what comes
# before it and the 4 octets of it
def step.over.cut(most: Nat, raw: String, c: Http.Cut) -> Maybe<&2, U32>:
  match c:
    case Http.NoCut{}:
      step.refuse.when(Http.octs.has(raw, step.head.most()))
    case Http.Cut{+before, after}:
      step.over.ended(most, step.head.past(String.length(before)), before,
        after)

# the status of a request refused for its size, from all the text of it
def step.refusal(most: Nat, +raw: String) -> Maybe<&2, U32>:
  step.over.cut(most, raw, Http.divide(raw, "\r\n\r\n"))

# what the reply to a refused request says
def step.refuse.why(body: Bool) -> String:
  match body:
    case True{}:
      "the request body is over the server's limit"
    case False{}:
      "the request head is over 65536 octets"

# the reply to a refused request
def step.refuse.reply(+status: U32) -> Http.Reply:
  Http.Reply{status, [], step.refuse.why(U32.is_eq(status, 413))}

# --- the server's own replies, adorned (laws/OwnRepliesAdorned.bend) ---

# the header fields of the head in what was read of a request, none when its
# head had not ended
def step.seen.cut(c: Http.Cut) -> List<&2, Http.Header>:
  match c:
    case Http.NoCut{}:
      []
    case Http.Cut{before, _after}:
      Qs.octets.headers(Http.head.list(Http.head.rest(String.lines(before))))

# the same, from the text
def step.seen(seen: String) -> List<&2, Http.Header>:
  step.seen.cut(Http.divide(Http.head.open(seen), "\r\n\r\n"))

# whether a name is this one, in any case
def step.named(name: String, lower: String) -> Bool:
  Http.target.whole(Http.target.after(lower, name))

# whether a field of this name says where a reply or its connection ends
def step.framing(+name: String) -> Bool:
  Bool.or(step.named(name, "content-length"),
    Bool.or(step.named(name, "connection"),
      step.named(name, "transfer-encoding")))

# whether a hook may give a reply this field: its name is a token, so that no
# reader takes it for another, and the field says nothing of framing
def step.may(h: Http.Header) -> Bool:
  Http.H{+name, _value} = h
  Bool.and(Http.method.ok(name), Bool.not(step.framing(name)))

# this field before the rest, when it may be there
def step.fields.at(
  may: Bool,
  h: Http.Header,
  rest: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match may:
    case True{}:
      h <> rest
    case False{}:
      rest

# the fields a hook may give
def step.fields(headers: List<&2, Http.Header>) -> List<&2, Http.Header>:
  match headers:
    case []:
      []
    case +h <> t:
      step.fields.at(step.may(h), h, step.fields(t))

# the server's reply with what a hook made of it: the status stays the
# server's, the fields are those the hook may give, and the body is the hook's
def step.adorned(own: Http.Reply, made: Http.Reply) -> Http.Reply:
  match own made:
    case Http.Reply{status, _headers, _body} Http.Reply{_status, headers, body}:
      Http.Reply{status, step.fields(headers), body}
    case own _:
      own

# the hook of a serve that has none: the server's replies are as it made them
def step.as.is(
  _headers: List<&2, Http.Header>,
  reply: Http.Reply
) -> Http.Reply:
  reply

# a reply of the server's own as `adorn` has it, given what was read of the
# request it answers
def step.adorn(
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  seen: String,
  +reply: Http.Reply
) -> Http.Reply:
  step.adorned(reply, adorn(step.seen(seen))(reply))

# what to do with a request as step.of has it, the server's own answer to a
# bad one adorned
def step.of.adorned(
  ~adorn: List<&2, Http.Header> -> Http.Reply -> Http.Reply,
  seen: String,
  req: Http.Request
) -> Step:
  match req:
    case Http.Bad{why}:
      Answer{step.adorn(~adorn, seen, Http.Reply{400, [], why})}
    case Http.Request{method, target, headers, body}:
      Call{Http.Request{method, target, headers, body}}

# what was heard of a request, once it is known whether it is refused
def step.asked.judged(over: Maybe<&2, U32>, raw: String) -> Heard:
  match over:
    case Some{status}:
      Refused{step.refuse.reply(status)}
    case None{}:
      step.asked(raw)

# the same, once it is known whether the text is too short to be refused
def step.asked.sized(most: Nat, +raw: String, quiet: Bool) -> Heard:
  match quiet:
    case True{}:
      step.asked(raw)
    case False{}:
      step.asked.judged(step.refusal(most, raw), raw)

# whether a request of `octets` octets cannot be refused: there is no limit on
# bodies, and it is too short for a head or a line to be
def step.quiet(most: Nat, +octets: Nat) -> Bool:
  match most:
    case 0n:
      Nat.is_lt(octets, step.head.most())
    case 1n+m:
      False{}

# a request of `octets` octets once nothing more of it is to come, or its
# refusal
def step.asked.within(+most: Nat, +raw: String, octets: Nat) -> Heard:
  step.asked.sized(most, raw, step.quiet(most, octets))

# --- stopping a request that is too large ---

# how a request stands against the limits while it arrives: its head has not
# ended; it has, and may go on while it takes `cap` octets at most (0: any
# number); or it is refused
type Gate is Data:
  Heading{}
  Open{cap: Nat}
  Shut{status: U32}

# whether it is refused
def step.gate.shut(g: Gate) -> Bool:
  match g:
    case Heading{}:
      False{}
    case Open{cap}:
      False{}
    case Shut{status}:
      True{}

# the gate of a request judged by all of it there is
def step.gate.judged(over: Maybe<&2, U32>, cap: Nat) -> Gate:
  match over:
    case Some{status}:
      Shut{status}
    case None{}:
      Open{cap}

# the most octets a request may take, its head divided off: the head's and the
# body's limit, or 0, any number, without one
def step.cap(most: Nat, c: Http.Cut) -> Nat:
  match most c:
    case 0n _:
      0n
    case 1n+m Http.NoCut{}:
      0n
    case 1n+m Http.Cut{before, after}:
      Nat.add(1n+m, Nat.add(String.length(before), 4n))

# a head that has not ended, once it is known whether it has had its limit
def step.gate.head(small: Bool) -> Gate:
  match small:
    case True{}:
      Heading{}
    case False{}:
      Shut{431}

# the gate of a request whose head has ended: one that cannot be refused
# (step.quiet) is not judged
def step.gate.ended(+most: Nat, +raw: String, quiet: Bool) -> Gate:
  match quiet:
    case True{}:
      Open{0n}
    case False{}:
      step.gate.judged(step.refusal(most, raw),
        step.cap(most, Http.divide(raw, "\r\n\r\n")))

# the gate of a request of `octets` octets, `raw`, that stands at `w`
def step.gate.of(+most: Nat, raw: String, +octets: Nat, w: Wait) -> Gate:
  match w:
    case Head{head}:
      step.gate.head(Nat.is_lt(octets, step.head.most()))
    case Body{body}:
      step.gate.ended(most, raw, step.quiet(most, octets))

# whether a walk waits at a line of the framing that has had the limit
def step.walk.long(w: Http.Walk) -> Bool:
  match w:
    case Http.Hold{fuel, rest}:
      Http.octs.has(rest, step.head.most())
    case _:
      False{}

# whether a request waits at such a line of its chunked body
def step.wait.long(w: Wait) -> Bool:
  match w:
    case Head{raw}:
      False{}
    case Body{body}:
      match body:
        case Http.Walking{walk}:
          step.walk.long(walk)
        case _:
          False{}

# a request past its head that is not all there, once it is known whether it is
# over its limit and whether a line of it is too long
def step.gate.body(over: Bool, long: Bool, cap: Nat) -> Gate:
  match over long:
    case True{} _:
      Shut{413}
    case False{} True{}:
      Shut{431}
    case False{} False{}:
      Open{cap}

# a request past its head: one that is all there is judged as a whole
# (step.asked.within)
def step.gate.open(+cap: Nat, +w: Wait, octets: Nat, done: Bool) -> Gate:
  match done:
    case True{}:
      Open{cap}
    case False{}:
      step.gate.body(step.large(cap, octets), step.wait.long(w), cap)

# the gate once the head is first seen to have ended, or not yet, after the
# text `text` arrived on a request that stood at `before`
def step.gate.first(
  +most: Nat,
  w: Wait,
  before: Wait,
  text: String,
  +octets: Nat
) -> Gate:
  match w:
    case Head{head}:
      step.gate.head(Nat.is_lt(octets, step.head.most()))
    case Body{body}:
      match before:
        case Head{raw}:
          step.gate.ended(most, raw ++ text, step.quiet(most, octets))
        case Body{was}:
          Open{0n}

# the gate once more text has arrived and the request stands at `w`
def step.gate.more(
  most: Nat,
  g: Gate,
  before: Wait,
  text: String,
  +w: Wait,
  octets: Nat
) -> Gate:
  match g:
    case Heading{}:
      step.gate.first(most, w, before, text, octets)
    case Open{cap}:
      step.gate.open(cap, w, octets, step.wait.done(w))
    case Shut{status}:
      Shut{status}

# where a request stands as it arrives, and against its limits, of which
# `most` is the body's
type Reading is Data:
  Reading{wait: Wait, gate: Gate, most: Nat}

# that of the first text of a request, of `octets` octets
def step.read.of(+most: Nat, +raw: String, octets: Nat) -> Reading:
  +w = step.wait.of(raw)
  Reading{w, step.gate.of(most, raw, octets, w), most}

# the same once `text` more has arrived, `octets` in all
def step.read.more(r: Reading, +text: String, octets: Nat) -> Reading:
  Reading{+w, g, +most} = r
  +n = step.wait.more(w, text)
  Reading{n, step.gate.more(most, g, w, text, n, octets), most}

# where it stands
def step.read.wait(r: Reading) -> Wait:
  Reading{wait, gate, most} = r
  wait

# the limit on its body
def step.read.most(r: Reading) -> Nat:
  Reading{wait, gate, most} = r
  most

# whether the server receives no more of it
def step.read.done(r: Reading) -> Bool:
  Reading{wait, gate, most} = r
  Bool.or(step.wait.done(wait), step.gate.shut(gate))

# whether a `100 Continue` that is asked for is sent: not when refused
def step.continues(r: Reading, asks: Bool) -> Bool:
  Reading{wait, gate, most} = r
  Bool.and(Bool.not(step.gate.shut(gate)), asks)

# --- a head or a line of a chunked body that arrives in pieces ---
# laws/HeadInPiecesSearchedOnce.bend, laws/ChunkLineInPiecesSearchedOnce.bend

# the end of an unended head that the next piece is searched with: its last 3
# characters, as the blank line has 4
def step.tail(+s: String) -> String:
  String.drop(s, Nat.sub(String.length(s), 3n))

# what the server keeps of a request between two receives: of one whose head
# has not ended, only the end of what there is of it (the pieces have all of
# it) and the limit on its body; of one inside a size line or the trailer
# section of a chunked body, what ends it (`pat`), the end of what there is of
# it and its octets, the walk's fuel less 1, its pieces (the last first), and
# the limits; of any other, where it stands
type Stand is Data:
  Unended{tail: String, most: Nat}
  Unline{pat: String, tail: String, size: Nat, fuel: Nat,
    line: List<&2, String>, cap: Nat, most: Nat}
  Stands{reading: Reading}

# what is kept of an unended line, `rest`, whose end is looked for in `from`
def step.unline(
  pat: String,
  from: String,
  +rest: String,
  fuel: Nat,
  cap: Nat,
  most: Nat
) -> Stand:
  Unline{pat, step.tail(from), String.length(rest), fuel, [rest], cap, most}

# the walk waits at a size line, or, that line having ended, at the trailer
# section, which ends at a blank line counted from the size line's CRLF
def step.stand.line(
  +rest: String,
  c: Http.Cut,
  fuel: Nat,
  cap: Nat,
  most: Nat
) -> Stand:
  match c:
    case Http.NoCut{}:
      step.unline("\r\n", rest, rest, fuel, cap, most)
    case Http.Cut{before, after}:
      step.unline("\r\n\r\n", "\r\n" ++ after, rest, fuel, cap, most)

# what is kept of a request past its head
def step.stand.body(h: Http.Hear, g: Gate, most: Nat) -> Stand:
  match h g:
    case Http.Walking{Http.Hold{1n+fuel, +rest}} Open{cap}:
      step.stand.line(rest, Http.divide(rest, "\r\n"), fuel, cap, most)
    case x y:
      Stands{Reading{Body{x}, y, most}}

# what is kept of a request that stands at `r`
def step.stand(r: Reading) -> Stand:
  Reading{wait, gate, most} = r
  match wait gate:
    case Head{raw} Heading{}:
      Unended{step.tail(raw), most}
    case Head{raw} g:
      Stands{Reading{Head{raw}, g, most}}
    case Body{h} g:
      step.stand.body(h, g, most)

# whether a text is one with no blank line in it
def step.unbroken(c: Http.Cut) -> Bool:
  match c:
    case Http.NoCut{}:
      True{}
    case Http.Cut{before, after}:
      False{}

# whether `text` more leaves a head or a line unended and within its limits,
# `octets` in all: then there is nothing to do but keep it
def step.stand.quiet(s: Stand, +text: String, +octets: Nat) -> Bool:
  match s:
    case Unended{tail, most}:
      Bool.and(Nat.is_lt(octets, step.head.most()),
        step.unbroken(Http.divide(tail ++ text, "\r\n\r\n")))
    case Unline{pat, tail, size, fuel, line, cap, most}:
      Bool.and(
        Nat.is_lt(Nat.add(String.length(text), size), step.head.most()),
        Bool.and(Bool.not(step.large(cap, octets)),
          Bool.not(String.contains(tail ++ text, pat))))
    case Stands{r}:
      False{}

# what is kept once such a text has arrived
def step.stand.more(s: Stand, +text: String) -> Stand:
  match s:
    case Unended{tail, most}:
      Unended{step.tail(tail ++ text), most}
    case Unline{pat, tail, size, fuel, line, cap, most}:
      +n = String.length(text)
      Unline{pat, step.tail(tail ++ text), Nat.add(n, size), Nat.add(n, fuel),
        text <> line, cap, most}
    case Stands{r}:
      Stands{r}

# whether a piece kept in its octets leaves a head unended and within its
# limit: `head` is its first 3 characters, `found` whether it has a blank line
# of its own, and `octets` all there are with it
# (laws/HeadSearchedInItsOctets.bend)
def step.open.quiet(
  tail: String,
  head: String,
  found: Bool,
  octets: Nat
) -> Bool:
  Bool.and(Nat.is_lt(octets, step.head.most()),
    Bool.and(Bool.not(found),
      step.unbroken(Http.divide(tail ++ head, "\r\n\r\n"))))

# where the request stands, given all the text of it, which only an unended
# head needs; a line's pieces are put together here, once
def step.stand.reading(s: Stand, raw: Unit -> String) -> Reading:
  match s:
    case Unended{tail, most}:
      Reading{Head{raw(Unit{})}, Heading{}, most}
    case Unline{pat, tail, size, fuel, line, cap, most}:
      Reading{Body{Http.Walking{Http.Hold{1n+fuel, Spec.wire.join(line)}}},
        Open{cap}, most}
    case Stands{r}:
      r

# the limit on its body
def step.stand.most(s: Stand) -> Nat:
  match s:
    case Unended{tail, most}:
      most
    case Unline{pat, tail, size, fuel, line, cap, most}:
      most
    case Stands{r}:
      step.read.most(r)

# how long, in ms, the next receive of a refused request waits once the server
# has read it out for `spent` ms; 0 when it is time to close
def step.linger.ms(spent: Nat) -> Nat:
  Nat.min(1000n, Nat.sub(5000n, spent))

# whether a client has said it sends nothing after this request: what
# `next.asked` says of its version and Connection fields is no
# (laws/ReplyIsNotCut.bend)
def step.done(old: Bool, req: Http.Request) -> Bool:
  match req:
    case Http.Bad{_why}:
      False{}
    case Http.Request{_method, _target, headers, _body}:
      Bool.not(Next.next.asked(Bool.pick(String, old, "HTTP/1.0", "HTTP/1.1"),
        Next.next.values(headers, "connection")))

# whether a reply's text is short: it has under 65536 characters. It walks no
# further than that
def step.short(body: String) -> Bool:
  Maybe.is_none(&2, String, Next.next.skip(65536n, body))

# a text body, and whether it is short
def step.short.of(+body: String) -> String & Bool:
  (body, step.short(body))

# what comes after a text reply, its body, and whether that is short, which is
# looked for only when the connection ends: on one that goes on, nothing asks
# and the body is not walked (laws/ReplyIsNotCut.bend)
def step.short.known(
  n: Next.Next,
  body: String
) -> Next.Next & (String & Bool):
  match n:
    case Next.Ends{}:
      (Next.Ends{}, step.short.of(body))
    case Next.Goes{old, left}:
      (Next.Goes{old, left}, (body, False{}))

# whether a connection's end reads the client out: not when the client has said
# it sends no more, the reply is short and nothing of the client's waits
def step.lingers(done: Bool, short: Bool, waits: Bool) -> Bool:
  Bool.or(waits, Bool.not(Bool.and(done, short)))

# --- between two requests (laws/IdleConnectionIsClosed.bend) ---

# how often, in ms, an idle connection that may be asked to end looks whether
# it is
def step.idle.look() -> Nat:
  100n

# the deadline of an idle connection's next receive, in ms, once it has been
# idle for `spent` ms, and whether it may be asked to end; 0 when its time is
# over
def step.idle.ms(most: Nat, look: Nat, asks: Bool, spent: Nat) -> Nat:
  match asks:
    case False{}:
      Nat.sub(most, spent)
    case True{}:
      Nat.min(look, Nat.sub(most, spent))

# what an idle connection's receive brought: the first of a request; nothing
# before its deadline; or the client's end of it
type Woke is Data:
  Begun{text: String}
  Still{}
  Gone{}

# octets that arrived, or none once the peer has closed
def step.woke.text(+text: String, closed: Bool) -> Woke:
  match closed:
    case True{}:
      Gone{}
    case False{}:
      Begun{text}

# a failed receive, once it is known whether its deadline passed
def step.woke.late(late: Bool) -> Woke:
  match late:
    case True{}:
      Still{}
    case False{}:
      Gone{}

# what an idle connection's receive brought. A client that closes between two
# requests, or whose connection fails there, asked for nothing, so nothing is
# logged.
def step.woke(res: Result<&1, &1, U32 & String, String>) -> Woke:
  match res:
    case Fail{(code, _why)}:
      step.woke.late(U32.is_eq(code, 110))
    case Done{+text}:
      step.woke.text(text, String.is_empty(text))

# --- making room (laws/ConnectionsMakeRoom.bend) ---

# whether a connection that could go on ends instead: the serve takes no more
# connections, so it waits for those it has, or every slot is taken, so the
# next connection would wait for one
def step.leaves(closing: Bool, full: Bool) -> Bool:
  Bool.or(closing, full)

# the same for a serve that keeps idle connections `idle` ms: with 0, every
# connection ends
def step.leaves.idle(idle: Nat, leaves: Bool) -> Bool:
  match idle:
    case 0n:
      True{}
    case 1n+_less:
      leaves

# --- stopping on a signal ---

# the limit a serve that never ends stops within, in ms, when the program
# names none; 0 would leave signals alone until the program asks
def step.stop.default() -> U32:
  8000

# how long, in ms after the signal, a connection that waits for a request is
# still answered
def step.stop.grace() -> U32:
  100

# how long, in ms after the limit, shut connections get to end
def step.stop.linger() -> U32:
  500

# how far a stop has got: idle connections are still answered; they have been
# ended; every connection has been shut
type Stage is Data:
  Answering{}
  Waiting{}
  Cutting{}

# what a stop does next
type Halt is Data:
  Halted{}
  Waits{ms: U32}
  CutsIdle{}
  CutsAll{}

# the first `ms` of a limit
def step.stop.within(ms: U32, limit: U32, short: Bool) -> U32:
  match short:
    case True{}:
      limit
    case False{}:
      ms

# when a stage is over, in ms after the signal: idle connections are answered
# for the grace, or the whole limit when that is shorter
def step.stop.over(s: Stage, +limit: U32) -> U32:
  match s:
    case Answering{}:
      step.stop.within(step.stop.grace(), limit,
        U32.is_lt(limit, step.stop.grace()))
    case Waiting{}:
      limit
    case Cutting{}:
      U32.add(limit, step.stop.linger())

# what ends a stage
def step.stop.cuts(s: Stage) -> Halt:
  match s:
    case Answering{}:
      CutsIdle{}
    case Waiting{}:
      CutsAll{}
    case Cutting{}:
      Halted{}

# the stage after one whose cut is made
def step.stop.then(s: Stage) -> Stage:
  match s:
    case Answering{}:
      Waiting{}
    case Waiting{}:
      Cutting{}
    case Cutting{}:
      Cutting{}

# a stage whose time is over, or not
def step.stop.due(s: Stage, limit: U32, due: Bool) -> Halt:
  match due:
    case True{}:
      step.stop.cuts(s)
    case False{}:
      Waits{step.stop.over(s, limit)}

# what a stop does in a stage, with nothing open or not
def step.stop.act(
  +s: Stage,
  +limit: U32,
  elapsed: U32,
  none: Bool
) -> Halt:
  match none:
    case True{}:
      Halted{}
    case False{}:
      step.stop.due(s, limit, U32.is_ge(elapsed, step.stop.over(s, limit)))

# what a stop does `elapsed` ms after the signal, with `open` accept loops and
# connections left (laws/StopsAreBounded.bend)
def step.stop.next(s: Stage, limit: U32, elapsed: U32, open: U32) -> Halt:
  step.stop.act(s, limit, elapsed, U32.is_eq(open, 0))
