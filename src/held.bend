# ezhttp/src/held: a request whose body stays in the octets it came in. The
# head is read as text; a body whose length the head gives is cut out of what
# was received, and nothing of it is read before a handler asks for its text.
# What is decided here is what src/step.bend and src/next.bend decide of the
# same request as one text (laws/HeldRequestIsTheRequest.bend).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./http.bend as Http
import ./next.bend as Next
import ./chunkline.bend as Line
import ./step.bend as Step
import ./qs.bend as Qs

# what the server has once it stops receiving: a request, its body beside it,
# with what comes after it on its connection; or what was heard as text. `old`
# says whether the client speaks HTTP/1.0 (step.old), and `seen` is what was
# read of a request the server may answer itself, as its hook gets it, "" when
# nothing is kept of it; the method of one that is bad is read from `line`, a text
# that starts as the request does (laws/RefusedHeadHasNoBody.bend)
type Held is Type:
  Held{req: Http.Request, body: Bytes.Bytes, after: Next.Next, old: Bool,
    line: String}
  Told{heard: Step.Heard, old: Bool, seen: String, line: String}

# --- what a head says of what comes after it ---

# after a head there is nothing to wait for; there is a body of so many
# octets; or what there is has to be followed as text
type Ahead is Data:
  Alone{}
  Measured{n: Nat}
  Followed{}

# a request whose head has arrived and gives its body's length: the head, its
# lines, where the body starts in what was received, and how many octets it has
type Want is Data:
  Want{before: String, lines: List<&2, String>, at: U32, size: Nat}

# whether its body is among this many octets received
def held.there(w: Want, have: Nat) -> Bool:
  Want{_before, _lines, at, size} = w
  Nat.is_ge(have, Nat.add(U32.to_nat(at), size))

# a body of so many octets, unless they are more than one buffer holds
def held.octets(+n: Nat, fits: Bool) -> Ahead:
  match fits:
    case False{}:
      Followed{}
    case True{}:
      Measured{n}

# what comes after a head with this framing
def held.framed(f: Http.Frame) -> Ahead:
  match f:
    case Http.Bare{}:
      Alone{}
    case Http.Sized{+n}:
      held.octets(n, Nat.is_lt(n, 2147483648n))
    case Http.Chunked{}:
      Followed{}
    case Http.Closed{}:
      Followed{}

# what comes after a head, given its lines
def held.ahead(before: String, +ls: List<&2, String>) -> Ahead:
  held.framed(Step.step.frame.lined(before, ls))

# a head's text without a blank line before it, its lines, and what it is
# refused for, if it is: the last asked once, and told to both readings that
# need it (laws/HeadFaultReadOnce.bend)
type Head is Data:
  Head{before: String, lines: List<&2, String>, fault: Maybe<&2, String>}

# what comes after a head, given what it is refused for
def held.ahead.of(h: Head) -> Ahead:
  Head{_before, +ls, fault} = h
  held.framed(Step.step.frame.head(fault, ls))

# the request of a head whose body of `size` octets starts at `at`
def held.want(h: Head, at: U32, size: Nat) -> Want:
  Head{before, ls, _fault} = h
  Want{before, ls, at, size}

# the head's text a wanted body follows
def held.read(w: Want) -> String:
  Want{before, _lines, _at, _size} = w
  before ++ "\r\n\r\n"

# what was read of a request whose body is awaited, if its head has arrived
def held.read.of(w: Maybe<&2, Want>) -> String:
  match w:
    case None{}:
      ""
    case Some{wanted}:
      held.read(wanted)

# the request of a head with nothing to wait for, given what is after it
def held.alone.of(h: Head, +after: String) -> Step.Heard:
  Head{+before, +ls, fault} = h
  Step.step.asked.of(Http.ask.sound(fault, ls, after), before, ls, after)

# --- a request whose head gives its body's length ---

# a request without its body
def held.bare(req: Http.Request) -> Http.Request:
  match req:
    case Http.Bad{why}:
      Http.Bad{why}
    case Http.Request{method, target, headers, _body}:
      Http.Request{method, target, headers, ""}

# the request of a target that is one, without its body
def held.aimed(method: String, aimed: Http.Aimed) -> Http.Request:
  Http.Aimed{target, headers} = aimed
  Http.Request{method, target, headers, ""}

# the request of a head, once it is known whether its target is one
def held.origin(
  +method: String,
  +target: String,
  ls: List<&2, String>,
  ok: Bool
) -> Http.Request:
  match ok:
    case False{}:
      Http.Bad{"the request-target is not in origin-form"}
    case True{}:
      held.aimed(method, Http.target.taken(Http.target.origin(target), method,
        target, Http.head.list(ls)))

# the same, given the words of its first line
def held.parts(ps: List<&2, String>, ls: List<&2, String>) -> Http.Request:
  match ps:
    case []:
      Http.Bad{"the request has no request line"}
    case +m <> rest:
      match rest:
        case []:
          Http.Bad{"the request line has no target"}
        case +t <> _version:
          held.origin(m, t, ls, Http.target.form(m, t, Http.target.origin(t)))

# the request of a head that is not refused, without its body
def held.head(ls: List<&2, String>) -> Http.Request:
  match ls:
    case []:
      Http.Bad{"the request has no request line"}
    case +h <> +t:
      held.parts(String.split(h, ' '), t)

# what is left after a body whose length the head gives: nothing that can be
# told when it gives it more than once
def held.left(
  codings: List<&2, String>,
  lens: List<&2, String>,
  left: String
) -> Maybe<&2, String>:
  match codings lens:
    case Nil{} Con{_, Nil{}}:
      Some{left}
    case _ _:
      None{}

# what comes after it, when the request is not bad
def held.next(
  bad: Bool,
  before: String,
  +ls: List<&2, String>,
  left: String
) -> Next.Next:
  match bad:
    case True{}:
      Next.Ends{}
    case False{}:
      Next.next.lined.by(before, ls,
        _u => held.left(
          Http.head.values(Http.head.rest(ls), "transfer-encoding"),
          Http.head.values(Http.head.rest(ls), "content-length"), left))

# --- the request as the server has it ---

# whether the client of what is held speaks HTTP/1.0
def held.old(h: Held) -> Bool:
  match h:
    case Held{req, body, after, old, _line}:
      old
    case Told{heard, old, _seen, _line}:
      old

# what is held of a request whose body has all arrived, given the text left
# after it: a bad one keeps the head its method is read from
def held.whole.of(
  req: Http.Request,
  body: Bytes.Bytes,
  old: Bool,
  before: String,
  ls: List<&2, String>,
  left: String
) -> Held:
  match req:
    case Http.Bad{why}:
      Held{Http.Bad{why}, body, Next.Ends{}, old, before}
    case Http.Request{method, target, headers, text}:
      Held{Http.Request{method, target, headers, text}, body,
        held.next(False{}, before, ls, left), old, ""}

# a request whose body has all arrived, given the text left after it
def held.whole(w: Want, body: Bytes.Bytes, left: String) -> Held:
  Want{before, +ls, _at, _size} = w
  held.whole.of(held.head(ls), body, Step.step.old(ls), before, ls, left)

# --- a chunked body read off its octets (laws/ChunkedBodyOffItsOctets.bend) ---

# whether a framing is by chunks
def held.chunked.of(f: Http.Frame) -> Bool:
  match f:
    case Http.Chunked{}:
      True{}
    case Http.Bare{}:
      False{}
    case Http.Sized{_n}:
      False{}
    case Http.Closed{}:
      False{}

# whether a head's body is read off its octets
def held.chunked(h: Head) -> Bool:
  Head{_before, +ls, fault} = h
  held.chunked.of(Step.step.frame.head(fault, ls))

# what becomes of a chunked body: it is all there, `clean` when nothing but
# the blank line is in its trailer section; its last chunk is there and no
# more will come; it is read as the head and `tail` are read as text; it is
# refused; or more of it is received
type Verdict is Data:
  Whole{clean: Bool}
  Cut{}
  Torn{tail: String}
  Refuse{status: U32}
  More{}

# a tail that reads as a body that stopped short does, when any of one arrived
def held.chunk.tail(total: Nat) -> String:
  match total:
    case 0n:
      ""
    case 1n+_more:
      "0"

# a body that stopped short: over the limit all the same, when more than that
# arrived (`large`)
def held.chunk.short(large: Bool, total: Nat) -> Verdict:
  match large:
    case True{}:
      Refuse{413}
    case False{}:
      Torn{held.chunk.tail(total)}

# a body the machine has not stopped in
def held.chunk.open(large: Bool) -> Verdict:
  match large:
    case True{}:
      Refuse{413}
    case False{}:
      More{}

# what the state says after a piece, `large` being whether more than the limit
# has arrived after the head, `total` octets
def held.chunk.state(s: Line.Scan, +large: Bool, total: Nat) -> Verdict:
  match s:
    case Line.Finished{clean}:
      Whole{clean}
    case Line.BadSize{}:
      Torn{"g\r\n"}
    case Line.Long{}:
      Refuse{431}
    case Line.Short{}:
      held.chunk.short(large, total)
    case Line.Size{_phase, _n, _digits, _len, _cr, _odd}:
      held.chunk.open(large)
    case Line.Octets{_left}:
      held.chunk.open(large)
    case Line.DataCr{}:
      held.chunk.open(large)
    case Line.DataLf{}:
      held.chunk.open(large)
    case Line.Torn{}:
      held.chunk.open(large)
    case Line.Trail{_matched, _total, _run}:
      held.chunk.open(large)

# the same, `over` being whether more than the limit has been walked
def held.chunk.see(
  over: Bool,
  s: Line.Scan,
  large: Bool,
  total: Nat
) -> Verdict:
  match over:
    case True{}:
      Refuse{413}
    case False{}:
      held.chunk.state(s, large, total)

# a body with its last chunk, its trailer section cut off or not
def held.chunk.cut(large: Bool) -> Verdict:
  match large:
    case True{}:
      Refuse{413}
    case False{}:
      Cut{}

# nothing more will come
def held.chunk.over(s: Line.Scan, +large: Bool, total: Nat) -> Verdict:
  match s:
    case Line.Trail{_matched, _total, _run}:
      held.chunk.cut(large)
    case _:
      held.chunk.short(large, total)

# the verdict once all there will ever be has been walked
def held.chunk.final(
  v: Verdict,
  s: Line.Scan,
  large: Bool,
  total: Nat
) -> Verdict:
  match v:
    case More{}:
      held.chunk.over(s, large, total)
    case other:
      other

# what is left after a whole body, when it may be taken as what is next
def held.chunk.left(keep: Bool, left: String) -> Maybe<&2, String>:
  match keep:
    case True{}:
      Some{left}
    case False{}:
      None{}

# what comes after a chunked request, `left` being what follows its body
def held.chunked.next(
  bad: Bool,
  before: String,
  +ls: List<&2, String>,
  left: Maybe<&2, String>
) -> Next.Next:
  match bad:
    case True{}:
      Next.Ends{}
    case False{}:
      Next.next.lined.by(before, ls,
        _u => Next.next.chunked(
          Http.head.values(Http.head.rest(ls), "transfer-encoding"),
          Http.head.values(Http.head.rest(ls), "content-length"), left))

# what is held of such a request: a bad one keeps the head its method is read
# from, as held.whole.of does
def held.chunked.of.req(
  req: Http.Request,
  body: Bytes.Bytes,
  old: Bool,
  before: String,
  ls: List<&2, String>,
  left: Maybe<&2, String>
) -> Held:
  match req:
    case Http.Bad{why}:
      Held{Http.Bad{why}, body, Next.Ends{}, old, before}
    case Http.Request{method, target, headers, text}:
      Held{Http.Request{method, target, headers, text}, body,
        held.chunked.next(False{}, before, ls, left), old, ""}

# a chunked request whose body has been read off its octets
def held.chunked.whole(
  w: Want,
  body: Bytes.Bytes,
  left: Maybe<&2, String>
) -> Held:
  Want{before, +ls, _at, _size} = w
  held.chunked.of.req(held.head(ls), body, Step.step.old(ls), before, ls, left)

# --- a body as text (laws/HeldBodyIsItsText.bend) ---

# octets as text, all of them ASCII or not
def held.decoded(s: String, ascii: Bool) -> String:
  match ascii:
    case True{}:
      s
    case False{}:
      Qs.octets.text(s)

# the octets from the last one on in front of the characters after them, and
# whether each of them is ASCII; the words are kept
def held.chars(
  n: Nat,
  got: Array<U32> & U32,
  +i: U32,
  acc: String,
  +ascii: Bool
) -> Array<U32> & (String & Bool):
  match n:
    case 0n:
      (words, _octet) = got
      (words, (acc, ascii))
    case 1n+n:
      (words, +octet) = got
      held.chars(n, Bytes.peek(words, U32.sub(i, 1)), U32.sub(i, 1),
        SCon{Chr{octet}, acc}, Bool.and(U32.is_lt(octet, 128), ascii))

def held.text.of(
  len: U32,
  r: Array<U32> & (String & Bool)
) -> Bytes.Bytes & String:
  (words, (s, ascii)) = r
  (Bytes.Bytes{len, words}, held.decoded(s, ascii))

# a body and its text: its octets decoded as UTF-8
def held.text(b: Bytes.Bytes) -> Bytes.Bytes & String:
  Bytes.Bytes{+len, words} = b
  held.text.of(len, held.chars(U32.to_nat(len),
    Bytes.peek(words, U32.sub(len, 1)), U32.sub(len, 1), "", True{}))
