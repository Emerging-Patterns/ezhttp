# proofs of laws/ChunkedBodyOffItsOctets.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../src/held.bend as Held
import ../src/chunkline.bend as Line
import ../laws/defs/ChunkedReading.bend as D
import ../laws/defs/HeldRequests.bend as H
import ../laws/ChunkedBodyOffItsOctets.bend as Laws
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/ChunksSettled.bend as C
import ./lemmas/ChunkOpenLine.bend as O
import ./lemmas/ChunkShorter.bend as Shorter
import ./lemmas/ChunkLines.bend as Lines
import ./lemmas/ChunkRead.bend as R
import ./lemmas/ChunkEnded.bend as E
import ./lemmas/ChunkNext.bend as N
import ./lemmas/ChunkShort.bend as Short
import ./lemmas/ChunkRefusal.bend as Refusal
import ./lemmas/ChunkRequest.bend as Req
import ./lemmas/ChunkUnfinished.bend as U
import ../laws/ReadStateMatchesWholeText.bend as State

# --- what is judged ---

def judged(over: Maybe<&2, U32>, raw: String) -> Step.Heard:
  Step.step.asked.judged(over, raw)

law open.le:
  for blank: Bool
  for +before: String
  {Nat.is_le(String.length(Http.head.open.step(blank, before)),
    String.length(before)) == True{} : Bool}

def open.le(blank, before):
  match blank:
    case True{}:
      Shorter.drop.le(before, 2n)
    case False{}:
      Shorter.le.self(String.length(before))

# the head of a request is not too long
law past.no:
  for +before: String
  for +e: {False{} == Step.step.head.past(String.length(before)) : Bool}
  {Step.step.head.past(String.length(Http.head.open(before))) == False{}
    : Bool}

def past.no(before, e):
  +lb = String.length(before)
  +lo = String.length(Http.head.open(before))
  +big = {Equal.trans(Bool, Nat.is_le(65533n, lb), Nat.is_lt(65532n, lb),
    False{}, Refusal.le.lt(65532n, lb),
    Equal.sym(Bool, False{}, Nat.is_lt(65532n, lb), e))
    : {Nat.is_le(65533n, lb) == False{} : Bool}}
  Equal.trans(Bool, Nat.is_lt(65532n, lo), Nat.is_le(65533n, lo), False{},
    Equal.sym(Bool, Nat.is_le(65533n, lo), Nat.is_lt(65532n, lo),
      Refusal.le.lt(65532n, lo)),
    Short.small.le(65533n, lo, lb,
      open.le(String.starts_with(before, "\r\n"), before), big))

# --- a text read as the head and another body ---

# nothing in it is refused for its size, so it is read as text
law quiet.read:
  for quiet: Bool
  for +raw: String
  for +n: Nat
  for +e: {Step.step.refusal(0n, raw) == None{} : Maybe<&2, U32>}
  {Step.step.asked.sized(0n, raw, quiet) == Step.step.asked(raw) : Step.Heard}

def quiet.read(quiet, raw, n, e):
  match quiet:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Maybe<&2, U32>, Step.Heard,
        v => Step.step.asked.judged(v, raw), Step.step.refusal(0n, raw),
        None{}, e)

# the request of a head and a text, and what comes after it
def heard.of(+before: String, +body: String) -> Step.Heard:
  +ls = String.lines(before)
  Step.step.asked.of(
    Req.by(Held.held.head(ls), Req.read.of(body)), before, ls, body)

law framed:
  for +before: String
  for +e: {True{} == Held.held.chunked(D.head(before)) : Bool}
  {Step.step.frame.lined(before, String.lines(before)) == Http.Chunked{}
    : Http.Frame}

def framed(before, e):
  +ls = String.lines(before)
  +f = Step.step.frame.head(Http.head.fault.of(before, ls), ls)
  Equal.sym(Http.Frame, Http.Chunked{}, f,
    Req.framed.is(f, Equal.sym(Bool, True{}, Held.held.chunked.of(f), e)))

law asked.cut:
  for +before: String
  for +tail: String
  for +e_head: {True{} == Held.held.chunked(D.head(before)) : Bool}
  {Step.step.asked.cut(Http.Cut{before, tail}) == heard.of(before, tail)
    : Step.Heard}

def asked.cut(before, tail, e_head):
  +ls = String.lines(before)
  Equal.cong(Http.Request, Step.Heard,
    r => Step.step.asked.of(r, before, ls, tail),
    Http.ask.lined(before, ls, tail),
    Req.by(Held.held.head(ls), Req.read.of(tail)),
    Req.sound.is(ls, Http.head.fault.of(before, ls), tail,
      Equal.sym(Bool, True{}, Held.held.chunked(D.head(before)), e_head)))

# the text a head and another body make, read
law other.asked:
  for +raw: String
  for +before: String
  for +body: String
  for +tail: String
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  {Step.step.asked(Http.head.open(before) ++ ("\r\n\r\n" ++ tail))
    == heard.of(Http.head.open(before), tail) : Step.Heard}

def other.asked(raw, before, body, tail, e, e_head):
  +b = Http.head.open(before)
  +t = b ++ ("\r\n\r\n" ++ tail)
  +cut = {Equal.trans(Http.Cut,
    Http.ask.open(Http.divide(t, "\r\n\r\n")),
    Http.ask.open(Http.Cut{b, tail}), Http.Cut{b, tail},
    Equal.cong(Http.Cut, Http.Cut, c => Http.ask.open(c),
      Http.divide(t, "\r\n\r\n"), Http.Cut{b, tail},
      Req.again.cut(raw, before, body, tail, e)),
    Equal.cong(String, Http.Cut, v => Http.Cut{v, tail}, Http.head.open(b), b,
      Req.opened(raw, before, body, e)))
    : {Http.ask.open(Http.divide(t, "\r\n\r\n")) == Http.Cut{b, tail}
      : Http.Cut}}
  Equal.trans(Step.Heard, Step.step.asked(t),
    Step.step.asked.cut(Http.Cut{b, tail}), heard.of(b, tail),
    Equal.cong(Http.Cut, Step.Heard, c => Step.step.asked.cut(c),
      Http.ask.open(Http.divide(t, "\r\n\r\n")), Http.Cut{b, tail}, cut),
    asked.cut(b, tail, e_head))

# and it is refused for nothing, when no line of its framing is too long
law other.fits:
  for +raw: String
  for +before: String
  for +body: String
  for +tail: String
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  for +e_long: {Step.step.lines.long(String.length(tail), tail) == False{}
    : Bool}
  {Step.step.refusal(0n, Http.head.open(before) ++ ("\r\n\r\n" ++ tail))
    == None{} : Maybe<&2, U32>}

def other.fits(raw, before, body, tail, e, e_head, e_past, e_long):
  +b = Http.head.open(before)
  +t = b ++ ("\r\n\r\n" ++ tail)
  %Equal.sym(Http.Cut, Http.divide(t, "\r\n\r\n"), Http.Cut{b, tail},
    Req.again.cut(raw, before, body, tail, e))
    : {Step.step.over.cut(0n, t, _) == None{} : Maybe<&2, U32>}
  %Equal.sym(Bool, Step.step.head.past(String.length(b)), False{},
    past.no(before, e_past))
    : {Step.step.over.ended(0n, _, b, tail) == None{} : Maybe<&2, U32>}
  %Equal.sym(String, Http.head.open(b), b, Req.opened(raw, before, body, e))
    : {Step.step.over.body(0n, Step.step.frame.lined(_, String.lines(_)), tail)
      == None{} : Maybe<&2, U32>}
  %Equal.sym(Http.Frame, Step.step.frame.lined(b, String.lines(b)),
    Http.Chunked{}, framed(b, e_head))
    : {Step.step.over.body(0n, _, tail) == None{} : Maybe<&2, U32>}
  %Equal.sym(Bool, Step.step.lines.long(String.length(tail), tail), False{},
    e_long)
    : {Step.step.over.framing(_, False{}) == None{} : Maybe<&2, U32>}
  {==}

# what follows a request that is bad is not looked at
law ends:
  for +req: Http.Request
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for +other: String
  for +why: String
  {Step.step.asked.of(Req.by(req, C.No{why}), before, ls, after)
    == Step.step.asked.of(Req.by(req, C.No{why}), before, ls, other)
    : Step.Heard}

def ends(req, before, ls, after, other, why):
  match req:
    case Http.Bad{_w}:
      {==}
    case Http.Request{_m, _t, _hs, _body}:
      {==}

# a text that reads as no body is heard the same after the head as the
# request's own is
law torn:
  for +raw: String
  for +before: String
  for +body: String
  for +tail: String
  for +why: String
  for +n: Nat
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  for +e_long: {Step.step.lines.long(String.length(tail), tail) == False{}
    : Bool}
  for +e_tail: {Req.read.of(tail) == C.No{why} : C.Read}
  for +e_body: {Req.read.of(body) == C.No{why} : C.Read}
  {Step.step.asked.within(0n,
      Http.head.open(before) ++ ("\r\n\r\n" ++ tail), n)
    == heard.of(Http.head.open(before), body) : Step.Heard}

def torn(
  raw,
  before,
  body,
  tail,
  why,
  n,
  e,
  e_head,
  e_past,
  e_long,
  e_tail,
  e_body
):
  +b = Http.head.open(before)
  +ls = String.lines(b)
  +t = b ++ ("\r\n\r\n" ++ tail)
  +req = Held.held.head(ls)
  Equal.trans(Step.Heard, Step.step.asked.within(0n, t, n), Step.step.asked(t),
    heard.of(b, body),
    quiet.read(Step.step.quiet(0n, n), t, n,
      other.fits(raw, before, body, tail, e, e_head, e_past, e_long)),
    Equal.trans(Step.Heard, Step.step.asked(t), heard.of(b, tail),
      heard.of(b, body), other.asked(raw, before, body, tail, e, e_head),
      Equal.trans(Step.Heard, heard.of(b, tail),
        Step.step.asked.of(Req.by(req, C.No{why}), b, ls, tail),
        heard.of(b, body),
        Equal.cong(C.Read, Step.Heard,
          r => Step.step.asked.of(Req.by(req, r), b, ls, tail),
          Req.read.of(tail), C.No{why}, e_tail),
        Equal.trans(Step.Heard,
          Step.step.asked.of(Req.by(req, C.No{why}), b, ls, tail),
          Step.step.asked.of(Req.by(req, C.No{why}), b, ls, body),
          heard.of(b, body), ends(req, b, ls, tail, body, why),
          Equal.cong(C.Read, Step.Heard,
            r => Step.step.asked.of(Req.by(req, r), b, ls, body),
            C.No{why}, Req.read.of(body),
            Equal.sym(C.Read, Req.read.of(body), C.No{why}, e_body))))))

# --- a body that reads ---

law yes.req:
  for req: Http.Request
  for +data: String
  {Req.by(req, C.Yes{data}) == H.with(req, data) : Http.Request}

def yes.req(req, data):
  match req:
    case Http.Bad{_why}:
      {==}
    case Http.Request{_m, _t, _hs, _body}:
      {==}

law yes.bad:
  for req: Http.Request
  for +data: String
  {Step.step.bad(H.with(req, data)) == Step.step.bad(req) : Bool}

def yes.bad(req, data):
  match req:
    case Http.Bad{_why}:
      {==}
    case Http.Request{_m, _t, _hs, _body}:
      {==}

law head.frame:
  for fault: Maybe<&2, String>
  for +ls: List<&2, String>
  for e: {Held.held.chunked.of(Step.step.frame.head(fault, ls)) == True{}
    : Bool}
  {Held.held.chunked.of(Step.step.frame(Http.head.coding(Http.head.rest(ls)),
    Http.head.values(Http.head.rest(ls), "content-length"))) == True{} : Bool}

def head.frame(fault, ls, e):
  match fault:
    case Some{_why}:
      M1.eq.bit.absurd(&2, {Held.held.chunked.of(Step.step.frame(
          Http.head.coding(Http.head.rest(ls)),
          Http.head.values(Http.head.rest(ls), "content-length"))) == True{}
          : Bool}, e)
    case None{}:
      e

# the frame of a head that is framed by chunks is found by its fields alone
law head.framed:
  for +before: String
  for +e: {Held.held.chunked(D.head(before)) == True{} : Bool}
  {Held.held.chunked.of(Step.step.frame(
    Http.head.coding(Http.head.rest(String.lines(before))),
    Http.head.values(Http.head.rest(String.lines(before)), "content-length")))
    == True{} : Bool}

def head.framed(before, e):
  +ls = String.lines(before)
  head.frame(Http.head.fault.of(before, ls), ls, e)

# next.of, the number of chunks it follows left open
def of.at(
  bad: Bool,
  before: String,
  +ls: List<&2, String>,
  most: Nat,
  after: String
) -> Next.Next:
  match bad:
    case True{}:
      Next.Ends{}
    case False{}:
      Next.next.lined.by(before, ls,
        _u => Next.next.left(
          Http.head.values(Http.head.rest(ls), "transfer-encoding"),
          Http.head.values(Http.head.rest(ls), "content-length"), most, after))

law of.is:
  for bad: Bool
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  {Next.next.of(bad, before, ls, after)
    == of.at(bad, before, ls, Next.next.most(), after) : Next.Next}

def of.is(bad, before, ls, after):
  match bad:
    case True{}:
      {==}
    case False{}:
      {==}

# what comes after it, bad or not
law yes.next:
  for bad: Bool
  for +before: String
  for +most: Nat
  for +body: String
  for +left: Maybe<&2, String>
  for +e_head: {True{} == Held.held.chunked(D.head(before)) : Bool}
  for +en: {Next.next.chunks(most, body) == left : Maybe<&2, String>}
  {of.at(bad, before, String.lines(before), most, body)
    == Held.held.chunked.next(bad, before, String.lines(before), left)
    : Next.Next}

def yes.next(bad, before, most, body, left, e_head, en):
  match bad:
    case True{}:
      {==}
    case False{}:
      +ls = String.lines(before)
      +framed = {Equal.sym(Bool, True{}, Held.held.chunked(D.head(before)),
        e_head) : {Held.held.chunked(D.head(before)) == True{} : Bool}}
      %en : {of.at(False{}, before, ls, most, body)
        == Held.held.chunked.next(False{}, before, ls, _) : Next.Next}
      Req.next.is(before, ls, most, body, head.framed(before, framed))

law taken:
  for +before: String
  for +body: String
  for +data: String
  for +left: Maybe<&2, String>
  for +most: Nat
  for +em: {Next.next.of(Step.step.bad(Held.held.head(String.lines(before))),
      before, String.lines(before), body)
    == of.at(Step.step.bad(Held.held.head(String.lines(before))), before,
      String.lines(before), most, body) : Next.Next}
  for +e_head: {True{} == Held.held.chunked(D.head(before)) : Bool}
  for +er: {Req.read.of(body) == C.Yes{data} : C.Read}
  for +en: {Next.next.chunks(most, body) == left
    : Maybe<&2, String>}
  {heard.of(before, body)
    == D.request(before, String.lines(before), data, left) : Step.Heard}

def taken(before, body, data, left, most, em, e_head, er, en):
  +ls = String.lines(before)
  +req = Held.held.head(ls)
  +w = H.with(req, data)
  +er2 = {Equal.trans(Http.Request, Req.by(req, Req.read.of(body)),
    Req.by(req, C.Yes{data}), w,
    Equal.cong(C.Read, Http.Request, r => Req.by(req, r), Req.read.of(body),
      C.Yes{data}, er),
    yes.req(req, data)) : {Req.by(req, Req.read.of(body)) == w : Http.Request}}
  +nx = {Equal.trans(Next.Next,
    Next.next.of(Step.step.bad(w), before, ls, body),
    Next.next.of(Step.step.bad(req), before, ls, body),
    Held.held.chunked.next(Step.step.bad(req), before, ls, left),
    Equal.cong(Bool, Next.Next, v => Next.next.of(v, before, ls, body),
      Step.step.bad(w), Step.step.bad(req), yes.bad(req, data)),
    Equal.trans(Next.Next,
      Next.next.of(Step.step.bad(req), before, ls, body),
      of.at(Step.step.bad(req), before, ls, most, body),
      Held.held.chunked.next(Step.step.bad(req), before, ls, left), em,
      yes.next(Step.step.bad(req), before, most, body, left, e_head, en)))
    : {Next.next.of(Step.step.bad(w), before, ls, body)
      == Held.held.chunked.next(Step.step.bad(req), before, ls, left)
      : Next.Next}}
  Equal.trans(Step.Heard, heard.of(before, body),
    Step.step.asked.of(w, before, ls, body), D.request(before, ls, data, left),
    Equal.cong(Http.Request, Step.Heard,
      r => Step.step.asked.of(r, before, ls, body),
      Req.by(req, Req.read.of(body)), w, er2),
    Equal.cong(Next.Next, Step.Heard, v => Step.Asked{w, v},
      Next.next.of(Step.step.bad(w), before, ls, body),
      Held.held.chunked.next(Step.step.bad(req), before, ls, left), nx))

# --- the law ---

# the request's own text is heard as its head and body
law own.asked:
  for +raw: String
  for +before: String
  for +body: String
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  {Step.step.asked(raw) == heard.of(Http.head.open(before), body) : Step.Heard}

def own.asked(raw, before, body, e, e_head):
  +b = Http.head.open(before)
  Equal.trans(Step.Heard, Step.step.asked(raw),
    Step.step.asked.cut(Http.Cut{b, body}), heard.of(b, body),
    Equal.cong(Http.Cut, Step.Heard,
      c => Step.step.asked.cut(Http.ask.open(c)),
      Http.divide(raw, "\r\n\r\n"), Http.Cut{before, body},
      Equal.sym(Http.Cut, Http.Cut{before, body},
        Http.divide(raw, "\r\n\r\n"), e)),
    asked.cut(b, body, e_head))

# why the request is refused is why its body is
law refusal.is:
  for +raw: String
  for +before: String
  for +body: String
  for +most: Nat
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  {Step.step.refusal(most, raw) == Refusal.said(most, body) : Maybe<&2, U32>}

def refusal.is(raw, before, body, most, e, e_head, e_past):
  +b = Http.head.open(before)
  %e : {Step.step.over.cut(most, raw, _) == Refusal.said(most, body)
    : Maybe<&2, U32>}
  %e_past : {Step.step.over.ended(most, _, before, body)
    == Refusal.said(most, body) : Maybe<&2, U32>}
  %Equal.sym(Http.Frame, Step.step.frame.lined(b, String.lines(b)),
    Http.Chunked{}, framed(b, e_head))
    : {Step.step.over.body(most, _, body) == Refusal.said(most, body)
      : Maybe<&2, U32>}
  Refusal.chunks(most, body)

# a short body is refused for nothing when there is no limit
law said.quiet:
  for +body: String
  for +e: {Nat.is_le(65536n, String.length(body)) == False{} : Bool}
  {None{} == Refusal.said(0n, body) : Maybe<&2, U32>}

def said.quiet(body, e):
  %Equal.sym(Bool, O.long(R.state(body)), False{}, Short.never(body, e))
    : {None{} == Refusal.why(False{}, _, False{}, E.over(R.state(body)))
      : Maybe<&2, U32>}
  {==}

law within.at:
  for quiet: Bool
  for +raw: String
  for +before: String
  for +body: String
  for most: Nat
  for +n: Nat
  for +eq: {quiet == Step.step.quiet(most, n) : Bool}
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  for +e_all: {True{} == Nat.is_le(String.length(body), n) : Bool}
  {Step.step.asked.sized(most, raw, quiet)
    == judged(Refusal.said(most, body), raw) : Step.Heard}

def within.at(quiet, raw, before, body, most, n, eq, e, e_head, e_past, e_all):
  match quiet:
    case False{}:
      Equal.cong(Maybe<&2, U32>, Step.Heard, v => judged(v, raw),
        Step.step.refusal(most, raw), Refusal.said(most, body),
        refusal.is(raw, before, body, most, e, e_head, e_past))
    case True{}:
      match most:
        case 1n+_m:
          M1.eq.bit.absurd(&2, {Step.step.asked.sized(1n+_m, raw, True{})
              == judged(Refusal.said(1n+_m, body), raw) : Step.Heard},
            Equal.sym(Bool, True{}, False{}, eq))
        case 0n:
          +lt = {Equal.sym(Bool, True{}, Nat.is_lt(n, 65536n), eq)
            : {Nat.is_lt(n, 65536n) == True{} : Bool}}
          +far = {Equal.trans(Bool, Nat.is_le(65536n, n),
            Bool.not(Nat.is_lt(n, 65536n)), False{},
            Equal.sym(Bool, Bool.not(Nat.is_lt(n, 65536n)),
              Nat.is_le(65536n, n), Lines.not.lt(65536n, n)),
            Equal.cong(Bool, Bool, v => Bool.not(v), Nat.is_lt(n, 65536n),
              True{}, lt)) : {Nat.is_le(65536n, n) == False{} : Bool}}
          +all = {Equal.sym(Bool, True{},
            Nat.is_le(String.length(body), n), e_all)
            : {Nat.is_le(String.length(body), n) == True{} : Bool}}
          +small = {Short.small.le(65536n, String.length(body), n, all, far)
            : {Nat.is_le(65536n, String.length(body)) == False{} : Bool}}
          Equal.cong(Maybe<&2, U32>, Step.Heard, v => judged(v, raw), None{},
            Refusal.said(0n, body), said.quiet(body, small))

law within.is:
  for +raw: String
  for +before: String
  for +body: String
  for +most: Nat
  for +n: Nat
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  for +e_all: {True{} == Nat.is_le(String.length(body), n) : Bool}
  {Step.step.asked.within(most, raw, n)
    == judged(Refusal.said(most, body), raw) : Step.Heard}

def within.is(raw, before, body, most, n, e, e_head, e_past, e_all):
  within.at(Step.step.quiet(most, n), raw, before, body, most, n, {==}, e,
    e_head, e_past, e_all)

# what the state says, when not too much has been walked: a body that has
# one octet or more
law judged.at:
  for s: Line.Scan
  for large: Bool
  for +raw: String
  for +before: String
  for +body: String
  for +data: String
  for +rest: String
  for +unmarked: Bool
  for +k: Nat
  for +n: Nat
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  for +m: Nat
  for +em: {Next.next.of(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), body)
    == of.at(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), m, body) : Next.Next}
  for er: @el: {O.long(s) == False{} : Bool} ->
    {Req.read.of(body) == R.reads(s, data) : C.Read}
  for en: @el: {O.long(s) == False{} : Bool} ->
    {Next.next.chunks(m, body) == N.left(s, unmarked, rest)
      : Maybe<&2, String>}
  {judged(Refusal.why(False{}, O.long(s), large, E.over(s)), raw)
    == D.heard(Held.held.chunk.final(
        Held.held.chunk.see(False{}, s, large, 1n+k), s, large, 1n+k),
      Http.head.open(before), String.lines(Http.head.open(before)), data, rest,
      unmarked, n) : Step.Heard}

# the body taken, the machine finished with it or its trailer section cut off
law judged.taken:
  for +raw: String
  for +before: String
  for +body: String
  for +data: String
  for +left: Maybe<&2, String>
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +er: {Req.read.of(body) == C.Yes{data} : C.Read}
  for +m: Nat
  for +em: {Next.next.of(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), body)
    == of.at(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), m, body) : Next.Next}
  for +en: {Next.next.chunks(m, body) == left : Maybe<&2, String>}
  {Step.step.asked(raw)
    == D.request(Http.head.open(before),
      String.lines(Http.head.open(before)), data, left) : Step.Heard}

def judged.taken(raw, before, body, data, left, e, e_head, er, m, em, en):
  +b = Http.head.open(before)
  +ls = String.lines(b)
  Equal.trans(Step.Heard, Step.step.asked(raw), heard.of(b, body),
    D.request(b, ls, data, left), own.asked(raw, before, body, e, e_head),
    taken(b, body, data, left, m, em, e_head, er, en))

# the body read as text after the head, another one in its place
law judged.torn:
  for +raw: String
  for +before: String
  for +body: String
  for +tail: String
  for +why: String
  for +n: Nat
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  for +e_long: {Step.step.lines.long(String.length(tail), tail) == False{}
    : Bool}
  for +e_tail: {Req.read.of(tail) == C.No{why} : C.Read}
  for +e_body: {Req.read.of(body) == C.No{why} : C.Read}
  {Step.step.asked(raw)
    == Step.step.asked.within(0n,
      Http.head.open(before) ++ ("\r\n\r\n" ++ tail), n) : Step.Heard}

def judged.torn(
  raw,
  before,
  body,
  tail,
  why,
  n,
  e,
  e_head,
  e_past,
  e_long,
  e_tail,
  e_body
):
  +b = Http.head.open(before)
  Equal.trans(Step.Heard, Step.step.asked(raw), heard.of(b, body),
    Step.step.asked.within(0n, b ++ ("\r\n\r\n" ++ tail), n),
    own.asked(raw, before, body, e, e_head),
    Equal.sym(Step.Heard,
      Step.step.asked.within(0n, b ++ ("\r\n\r\n" ++ tail), n),
      heard.of(b, body),
      torn(raw, before, body, tail, why, n, e, e_head, e_past, e_long, e_tail,
        e_body)))

law and.no:
  for b: Bool
  {Step.step.refuse.large(Bool.and(b, False{})) == None{} : Maybe<&2, U32>}

def and.no(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def judged.at(
  s,
  large,
  raw,
  before,
  body,
  data,
  rest,
  unmarked,
  k,
  n,
  e,
  e_head,
  e_past,
  m,
  em,
  er,
  en
):
  match s:
    case Line.Long{}:
      {==}
    case Line.Finished{+clean}:
      +left = Held.held.chunk.left(Bool.and(clean, unmarked), rest)
      %Equal.sym(Maybe<&2, U32>, Step.step.refuse.large(
          Bool.and(large, False{})), None{}, and.no(large))
        : {judged(_, raw)
          == D.request(Http.head.open(before),
            String.lines(Http.head.open(before)), data, left) : Step.Heard}
      judged.taken(raw, before, body, data, left, e, e_head, er({==}),
        m, em, en({==}))
    case Line.BadSize{}:
      %Equal.sym(Maybe<&2, U32>, Step.step.refuse.large(
          Bool.and(large, False{})), None{}, and.no(large))
        : {judged(_, raw)
          == Step.step.asked.within(0n,
            Http.head.open(before) ++ ("\r\n\r\n" ++ "g\r\n"), n)
          : Step.Heard}
      judged.torn(raw, before, body, "g\r\n", Http.chunk.bad(), n, e, e_head,
        e_past, {==}, {==}, er({==}))
    case Line.Trail{_m, _total, _run}:
      match large:
        case True{}:
          {==}
        case False{}:
          judged.taken(raw, before, body, data, None{}, e, e_head, er({==}),
            m, em, en({==}))
    case Line.Short{}:
      match large:
        case True{}:
          {==}
        case False{}:
          judged.torn(raw, before, body, "0", Http.chunk.short(), n, e,
            e_head, e_past, {==}, {==}, er({==}))
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      match large:
        case True{}:
          {==}
        case False{}:
          judged.torn(raw, before, body, "0", Http.chunk.short(), n, e,
            e_head, e_past, {==}, {==}, er({==}))
    case Line.Octets{_left}:
      match large:
        case True{}:
          {==}
        case False{}:
          judged.torn(raw, before, body, "0", Http.chunk.short(), n, e,
            e_head, e_past, {==}, {==}, er({==}))
    case Line.DataCr{}:
      match large:
        case True{}:
          {==}
        case False{}:
          judged.torn(raw, before, body, "0", Http.chunk.short(), n, e,
            e_head, e_past, {==}, {==}, er({==}))
    case Line.DataLf{}:
      match large:
        case True{}:
          {==}
        case False{}:
          judged.torn(raw, before, body, "0", Http.chunk.short(), n, e,
            e_head, e_past, {==}, {==}, er({==}))
    case Line.Torn{}:
      match large:
        case True{}:
          {==}
        case False{}:
          judged.torn(raw, before, body, "0", Http.chunk.short(), n, e,
            e_head, e_past, {==}, {==}, er({==}))

# what the state says of a body, walked too far or not
law judged.walked:
  for over: Bool
  for +s: Line.Scan
  for +large: Bool
  for +raw: String
  for +before: String
  for +body: String
  for +data: String
  for +rest: String
  for +unmarked: Bool
  for +k: Nat
  for +n: Nat
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  for +m: Nat
  for +em: {Next.next.of(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), body)
    == of.at(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), m, body) : Next.Next}
  for er: @el: {O.long(s) == False{} : Bool} ->
    {Req.read.of(body) == R.reads(s, data) : C.Read}
  for en: @el: {O.long(s) == False{} : Bool} ->
    {Next.next.chunks(m, body) == N.left(s, unmarked, rest)
      : Maybe<&2, String>}
  {judged(Refusal.why(over, O.long(s), large, E.over(s)), raw)
    == D.heard(Held.held.chunk.final(
        Held.held.chunk.see(over, s, large, 1n+k), s, large, 1n+k),
      Http.head.open(before), String.lines(Http.head.open(before)), data, rest,
      unmarked, n) : Step.Heard}

def judged.walked(
  over,
  s,
  large,
  raw,
  before,
  body,
  data,
  rest,
  unmarked,
  k,
  n,
  e,
  e_head,
  e_past,
  m,
  em,
  er,
  en
):
  match over:
    case True{}:
      {==}
    case False{}:
      judged.at(s, large, raw, before, body, data, rest, unmarked, k, n, e,
        e_head, e_past, m, em, er, en)

# --- the body, none or some ---

# with no body there is nothing to walk
law read.none:
  for most: Nat
  for +raw: String
  for +before: String
  for +n: Nat
  for +e: {Http.Cut{before, ""} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  {judged(Refusal.said(most, ""), raw)
    == D.reading(most, Http.head.open(before), "", n) : Step.Heard}

def read.none(most, raw, before, n, e, e_head, e_past):
  match most:
    case 0n:
      judged.torn(raw, before, "", "", "the chunked body is truncated", n, e,
        e_head, e_past, {==}, {==}, {==})
    case 1n+_m:
      judged.torn(raw, before, "", "", "the chunked body is truncated", n, e,
        e_head, e_past, {==}, {==}, {==})

law read.some:
  for +most: Nat
  for +raw: String
  for +before: String
  for +c: Char
  for +t: String
  for +n: Nat
  for +e: {Http.Cut{before, SCon{c, t}} == Http.divide(raw, "\r\n\r\n")
    : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  for +m: Nat
  for +e_most: {Nat.is_le(String.length(SCon{c, t}), m) == True{} : Bool}
  for +em: {Next.next.of(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), SCon{c, t})
    == of.at(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), m, SCon{c, t}) : Next.Next}
  {judged(Refusal.said(most, SCon{c, t}), raw)
    == D.reading(most, Http.head.open(before), SCon{c, t}, n) : Step.Heard}

def read.some(most, raw, before, c, t, n, e, e_head, e_past, m, e_most, em):
  +body = {SCon{c, t} : String}
  +s = R.state(body)
  +walked = N.walked(body)
  judged.walked(Step.step.large(most, walked), s,
    Step.step.large(most, String.length(body)), raw, before, body,
    R.data(body), String.drop(body, walked), N.unmarked(body),
    String.length(t), n, e, e_head, e_past, m, em,
    el => Refusal.read.at(c, t, el),
    el => Refusal.next.at(m, body, e_most, el))

law read.all:
  for +most: Nat
  for +raw: String
  for +before: String
  for body: String
  for +n: Nat
  for +e: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e_head: {True{}
    == Held.held.chunked(D.head(Http.head.open(before))) : Bool}
  for +e_past: {False{} == Step.step.head.past(String.length(before)) : Bool}
  for +m: Nat
  for +e_most: {Nat.is_le(String.length(body), m) == True{} : Bool}
  for +em: {Next.next.of(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), body)
    == of.at(Step.step.bad(Held.held.head(
        String.lines(Http.head.open(before)))), Http.head.open(before),
      String.lines(Http.head.open(before)), m, body) : Next.Next}
  {judged(Refusal.said(most, body), raw)
    == D.reading(most, Http.head.open(before), body, n) : Step.Heard}

def read.all(most, raw, before, body, n, e, e_head, e_past, m, e_most, em):
  match body:
    case SNil{}:
      read.none(most, raw, before, n, e, e_head, e_past)
    case SCon{+c, +t}:
      read.some(most, raw, before, c, t, n, e, e_head, e_past, m, e_most, em)

def Laws.chunked_read(
  raw,
  before,
  body,
  most,
  n,
  e,
  e_head,
  e_past,
  e_most,
  e_all
):
  Equal.trans(Step.Heard, Step.step.asked.within(most, raw, n),
    judged(Refusal.said(most, body), raw),
    D.reading(most, Http.head.open(before), body, n),
    within.is(raw, before, body, most, n, e, e_head, e_past, e_all),
    read.all(most, raw, before, body, n, e, e_head, e_past, Next.next.most(),
      Equal.sym(Bool, True{},
        Nat.is_le(String.length(body), Next.next.most()), e_most),
      of.is(Step.step.bad(Held.held.head(
          String.lines(Http.head.open(before)))), Http.head.open(before),
        String.lines(Http.head.open(before)), body)))

# --- a body the machine is still in ---

def Laws.chunked_unfinished(raw, before, body, e, e_head, e_open):
  +b = Http.head.open(before)
  +going = {Equal.sym(Bool, False{}, Line.scan.stops(R.state(body)), e_open)
    : {Line.scan.stops(R.state(body)) == False{} : Bool}}
  +w = Http.walk(String.length(body), body)
  +long = {Refusal.open.long(R.state(body), going)
    : {O.long(R.state(body)) == False{} : Bool}}
  +done = {Equal.trans(Bool, Http.walk.done(w),
    Http.chunks.ended(String.length(body), Http.divide(body, "\r\n")),
    False{}, State.walk_done(String.length(body), body),
    Equal.trans(Bool, Http.chunks.ended(String.length(body),
        Http.divide(body, "\r\n")), E.over(R.state(body)), False{},
      Refusal.ended.at(body, long), Refusal.open.over(R.state(body), going)))
    : {Http.walk.done(w) == False{} : Bool}}
  +torn = {U.sound(String.length(body), body, going)
    : {Step.step.torn.walk(w) == False{} : Bool}}
  %e : {Step.step.wait.done(Step.step.wait.at(raw, Http.ask.open(_)))
    == False{} : Bool}
  %Equal.sym(Http.Frame, Step.step.frame.lined(b, String.lines(b)),
    Http.Chunked{}, framed(b, e_head))
    : {Step.step.settled(Http.hear.body(_, body)) == False{} : Bool}
  %Equal.sym(Bool, Http.walk.done(w), False{}, done)
    : {Bool.or(_, Step.step.torn.walk(w)) == False{} : Bool}
  torn
