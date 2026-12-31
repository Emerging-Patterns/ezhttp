# why a chunked body is refused for its size, from the state the machine
# stopped in: today walks the octets the limit allows, the machine all of them
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../../src/step.bend as Step
import ../../src/chunkline.bend as Line
import ../../laws/OneOctetPerChar.bend as L1
import ./BaseEqualities.bend as M1
import ./ChunkTrailer.bend as T
import ./ChunkOpenLine.bend as O
import ./ChunkRead.bend as R
import ./ChunkEnded.bend as E
import ./ChunkShorter.bend as Shorter
import ./ChunkLines.bend as Lines
import ./ChunkNext.bend as N
import ./ChunksSettled.bend as C

# --- the walks, at the fuel today gives them ---

law succ.lt:
  for +n: Nat
  {Nat.is_lt(1n+n, 2n+n) == True{} : Bool}

def succ.lt(n):
  T.lt_of_le(1n+n, 1n+n, Shorter.le.self(1n+n))

law lines.at:
  for w: String
  {Step.step.lines.long(String.length(w), w) == O.long(R.state(w)) : Bool}

def lines.at(w):
  match w:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      +s = {SCon{c, t} : String}
      Lines.cut.long(Http.divide(s, "\r\n"), s, String.length(t), {==},
        succ.lt(String.length(t)), Lines.lines(String.length(t)))

law ended.at:
  for w: String
  for +el: {O.long(R.state(w)) == False{} : Bool}
  {Http.chunks.ended(String.length(w), Http.divide(w, "\r\n"))
    == E.over(R.state(w)) : Bool}

def ended.at(w, el):
  match w:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      +s = {SCon{c, t} : String}
      E.cut.ended(Http.divide(s, "\r\n"), s, String.length(t), {==},
        succ.lt(String.length(t)), el, E.ended(String.length(t)))

# a body of one octet or more reads as the machine leaves it
law read.at:
  for +c: Char
  for +t: String
  for +el: {O.long(R.state(SCon{c, t})) == False{} : Bool}
  {C.read(String.length(SCon{c, t}), Http.divide(SCon{c, t}, "\r\n"))
    == R.reads(R.state(SCon{c, t}), R.data(SCon{c, t})) : C.Read}

def read.at(c, t, el):
  +s = {SCon{c, t} : String}
  R.cut.read(Http.divide(s, "\r\n"), s, String.length(t), {==},
    succ.lt(String.length(t)), el, R.read(String.length(t)))

law next.at:
  for m: Nat
  for +s: String
  for +e: {Nat.is_le(String.length(s), m) == True{} : Bool}
  for +el: {O.long(R.state(s)) == False{} : Bool}
  {Next.next.chunks(m, s)
    == N.left(R.state(s), N.unmarked(s), String.drop(s, N.walked(s)))
    : Maybe<&2, String>}

law next.none:
  for s: String
  for e: {Nat.is_le(String.length(s), 0n) == True{} : Bool}
  {None{} == N.left(R.state(s), N.unmarked(s), String.drop(s, N.walked(s)))
    : Maybe<&2, String>}

def next.none(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{_c, _t}:
      M1.eq.bit.absurd(&2, {None{} == N.left(R.state(SCon{_c, _t}),
          N.unmarked(SCon{_c, _t}),
          String.drop(SCon{_c, _t}, N.walked(SCon{_c, _t})))
          : Maybe<&2, String>}, e)

def next.at(m, s, e, el):
  match m:
    case 0n:
      next.none(s, e)
    case 1n+ +g:
      N.cut.next(Http.divide(s, "\r\n"), s, g, {==},
        T.lt_of_le(String.length(s), 1n+g, e), el, N.next(g))

# --- where the machine stops ---

law stuck:
  for t: String
  for +s: Line.Scan
  for +e: {Line.scan.stops(s) == True{} : Bool}
  {Line.scan.text(t, s) == s : Line.Scan}

law stuck.octet:
  for +s: Line.Scan
  for +c: Char
  for e: {Line.scan.stops(s) == True{} : Bool}
  {Line.scan.octet(s, c) == s : Line.Scan}

def stuck.octet(s, c, e):
  match s:
    case Line.Finished{_clean}:
      {==}
    case Line.BadSize{}:
      {==}
    case Line.Long{}:
      {==}
    case Line.Short{}:
      {==}
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      M1.eq.bit.absurd(&2, {Line.scan.octet(s, c) == s : Line.Scan}, e)
    case Line.Octets{_left}:
      M1.eq.bit.absurd(&2, {Line.scan.octet(s, c) == s : Line.Scan}, e)
    case Line.DataCr{}:
      M1.eq.bit.absurd(&2, {Line.scan.octet(s, c) == s : Line.Scan}, e)
    case Line.DataLf{}:
      M1.eq.bit.absurd(&2, {Line.scan.octet(s, c) == s : Line.Scan}, e)
    case Line.Torn{}:
      M1.eq.bit.absurd(&2, {Line.scan.octet(s, c) == s : Line.Scan}, e)
    case Line.Trail{_m, _total, _run}:
      M1.eq.bit.absurd(&2, {Line.scan.octet(s, c) == s : Line.Scan}, e)

def stuck(t, s, e):
  match t:
    case SNil{}:
      {==}
    case SCon{+c, +rest}:
      %Equal.sym(Line.Scan, Line.scan.octet(s, c), s, stuck.octet(s, c, e))
        : {Line.scan.text(rest, _) == s : Line.Scan}
      stuck(rest, s, e)

# a walk that stops within the first k octets ends the same on those alone
law take.same:
  for b: String
  for k: Nat
  for +s: Line.Scan
  for +e: {Nat.is_le(Line.scan.walked(b, s), k) == True{} : Bool}
  {Line.scan.text(String.take(b, k), s) == Line.scan.text(b, s) : Line.Scan}

law take.step:
  for stop: Bool
  for +c: Char
  for +t: String
  for k: Nat
  for +s: Line.Scan
  for +es: {stop == Line.scan.stops(s) : Bool}
  for +e: {Nat.is_le(Line.scan.walk.on(stop,
    _u => 1n+Line.scan.walked(t, Line.scan.octet(s, c))), k) == True{} : Bool}
  for ih: @j: Nat -> @el: {Nat.is_le(Line.scan.walked(t,
      Line.scan.octet(s, c)), j) == True{} : Bool} ->
    {Line.scan.text(String.take(t, j), Line.scan.octet(s, c))
      == Line.scan.text(t, Line.scan.octet(s, c)) : Line.Scan}
  {Line.scan.text(String.take(SCon{c, t}, k), s)
    == Line.scan.text(SCon{c, t}, s) : Line.Scan}

def take.step(stop, c, t, k, s, es, e, ih):
  match stop:
    case True{}:
      +yes = {Equal.sym(Bool, True{}, Line.scan.stops(s), es)
        : {Line.scan.stops(s) == True{} : Bool}}
      Equal.trans(Line.Scan, Line.scan.text(String.take(SCon{c, t}, k), s), s,
        Line.scan.text(SCon{c, t}, s), stuck(String.take(SCon{c, t}, k), s, yes),
        Equal.sym(Line.Scan, Line.scan.text(SCon{c, t}, s), s,
          stuck(SCon{c, t}, s, yes)))
    case False{}:
      match k:
        case 0n:
          M1.eq.bit.absurd(&2, {Line.scan.text(String.take(SCon{c, t}, 0n), s)
              == Line.scan.text(SCon{c, t}, s) : Line.Scan}, e)
        case 1n+j:
          ih(j, e)

def take.same(b, k, s, e):
  match b:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      take.step(Line.scan.stops(s), c, t, k, s, {==}, e,
        j => el => take.same(t, j, Line.scan.octet(s, c), el))

law lt.zero:
  for k: Nat
  for e: {Nat.is_lt(k, 0n) == True{} : Bool}
  {False{} == True{} : Bool}

def lt.zero(k, e):
  match k:
    case 0n:
      e
    case 1n+_j:
      e

# and one that goes further has not stopped on them
law take.going:
  for b: String
  for k: Nat
  for +s: Line.Scan
  for +e: {Nat.is_lt(k, Line.scan.walked(b, s)) == True{} : Bool}
  {Line.scan.stops(Line.scan.text(String.take(b, k), s)) == False{} : Bool}

law going.step:
  for stop: Bool
  for +c: Char
  for +t: String
  for k: Nat
  for +s: Line.Scan
  for +es: {stop == Line.scan.stops(s) : Bool}
  for +e: {Nat.is_lt(k, Line.scan.walk.on(stop,
    _u => 1n+Line.scan.walked(t, Line.scan.octet(s, c)))) == True{} : Bool}
  for ih: @j: Nat -> @el: {Nat.is_lt(j, Line.scan.walked(t,
      Line.scan.octet(s, c))) == True{} : Bool} ->
    {Line.scan.stops(Line.scan.text(String.take(t, j), Line.scan.octet(s, c)))
      == False{} : Bool}
  {Line.scan.stops(Line.scan.text(String.take(SCon{c, t}, k), s)) == False{}
    : Bool}

def going.step(stop, c, t, k, s, es, e, ih):
  match stop:
    case True{}:
      M1.eq.bit.absurd(&2, {Line.scan.stops(Line.scan.text(
          String.take(SCon{c, t}, k), s)) == False{} : Bool}, lt.zero(k, e))
    case False{}:
      match k:
        case 0n:
          Equal.sym(Bool, False{}, Line.scan.stops(s), es)
        case 1n+j:
          ih(j, e)

def take.going(b, k, s, e):
  match b:
    case SNil{}:
      M1.eq.bit.absurd(&2, {Line.scan.stops(Line.scan.text(
          String.take("", k), s)) == False{} : Bool}, lt.zero(k, e))
    case SCon{+c, +t}:
      going.step(Line.scan.stops(s), c, t, k, s, {==}, e,
        j => el => take.going(t, j, Line.scan.octet(s, c), el))

# no more is walked than there is
law walked.le:
  for b: String
  for +s: Line.Scan
  {Nat.is_le(Line.scan.walked(b, s), String.length(b)) == True{} : Bool}

law walked.step:
  for stop: Bool
  for +w: Nat
  for +n: Nat
  for e: {Nat.is_le(w, n) == True{} : Bool}
  {Nat.is_le(Line.scan.walk.on(stop, _u => 1n+w), 1n+n) == True{} : Bool}

def walked.step(stop, w, n, e):
  match stop:
    case True{}:
      {==}
    case False{}:
      e

def walked.le(b, s):
  match b:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      walked.step(Line.scan.stops(s), Line.scan.walked(t,
        Line.scan.octet(s, c)), String.length(t),
        walked.le(t, Line.scan.octet(s, c)))

# a state that has not stopped is neither too long nor over
law open.long:
  for +s: Line.Scan
  for e: {Line.scan.stops(s) == False{} : Bool}
  {O.long(s) == False{} : Bool}

def open.long(s, e):
  match s:
    case Line.Long{}:
      M1.eq.bit.absurd(&2, {O.long(s) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case Line.Finished{_clean}:
      {==}
    case Line.BadSize{}:
      {==}
    case Line.Short{}:
      {==}
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.Octets{_left}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      {==}

law open.over:
  for +s: Line.Scan
  for e: {Line.scan.stops(s) == False{} : Bool}
  {E.over(s) == False{} : Bool}

def open.over(s, e):
  match s:
    case Line.Long{}:
      {==}
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, {E.over(s) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case Line.BadSize{}:
      M1.eq.bit.absurd(&2, {E.over(s) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case Line.Short{}:
      {==}
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.Octets{_left}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      {==}

# --- the refusal ---

# why a body is refused: `over` is whether more than the limit has been
# walked, `long` whether a line is too long, `large` whether more than the
# limit has arrived and `done` whether the body is over
def why(over: Bool, long: Bool, large: Bool, done: Bool) -> Maybe<&2, U32>:
  match over long:
    case True{} _:
      Some{413}
    case False{} True{}:
      Some{431}
    case False{} False{}:
      Step.step.refuse.large(Bool.and(large, Bool.not(done)))

# today's refusal of a body, as the machine's state says
def said(+most: Nat, +body: String) -> Maybe<&2, U32>:
  why(Step.step.large(most, N.walked(body)), O.long(R.state(body)),
    Step.step.large(most, String.length(body)), E.over(R.state(body)))

law unended.is:
  for more: Bool
  for +w: String
  for +el: {O.long(R.state(w)) == False{} : Bool}
  {Step.step.unended.more(more, w)
    == Bool.and(more, Bool.not(E.over(R.state(w)))) : Bool}

def unended.is(more, w, el):
  match more:
    case False{}:
      {==}
    case True{}:
      Equal.cong(Bool, Bool, v => Bool.not(v), Step.step.ended(w),
        E.over(R.state(w)), ended.at(w, el))

law limited.long:
  for long: Bool
  for +more: Bool
  for +w: String
  for +s: Line.Scan
  for +el: {long == O.long(R.state(w)) : Bool}
  for +es: {R.state(w) == s : Line.Scan}
  {Step.step.over.framing(long, Step.step.unended.more(more, w))
    == why(False{}, long, more, E.over(s)) : Maybe<&2, U32>}

def limited.long(long, more, w, s, el, es):
  match long:
    case True{}:
      {==}
    case False{}:
      +no = {Equal.sym(Bool, False{}, O.long(R.state(w)), el)
        : {O.long(R.state(w)) == False{} : Bool}}
      %es : {Step.step.refuse.large(Step.step.unended.more(more, w))
        == Step.step.refuse.large(Bool.and(more, Bool.not(E.over(_))))
        : Maybe<&2, U32>}
      Equal.cong(Bool, Maybe<&2, U32>, v => Step.step.refuse.large(v),
        Step.step.unended.more(more, w),
        Bool.and(more, Bool.not(E.over(R.state(w)))), unended.is(more, w, no))

# more octets walked than a number means more octets than it
law lt.le:
  for k: Nat
  for w: Nat
  for n: Nat
  for +e1: {Nat.is_lt(k, w) == True{} : Bool}
  for +e2: {Nat.is_le(w, n) == True{} : Bool}
  {Nat.is_lt(k, n) == True{} : Bool}

def lt.le(k, w, n, e1, e2):
  match k w n:
    case _ 0n _:
      M1.eq.bit.absurd(&2, {Nat.is_lt(k, n) == True{} : Bool}, lt.zero(k, e1))
    case 0n 1n+_q 0n:
      M1.eq.bit.absurd(&2, {Nat.is_lt(0n, 0n) == True{} : Bool}, e2)
    case 1n+_p 1n+_q 0n:
      M1.eq.bit.absurd(&2, {Nat.is_lt(1n+_p, 0n) == True{} : Bool}, e2)
    case 0n 1n+_q 1n+_r:
      {==}
    case 1n+p 1n+q 1n+r:
      lt.le(p, q, r, e1, e2)

law le.lt:
  for k: Nat
  for n: Nat
  {Nat.is_le(1n+k, n) == Nat.is_lt(k, n) : Bool}

def le.lt(k, n):
  match k n:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      match q:
        case 0n:
          {==}
        case 1n+_r:
          {==}
    case 1n+_p 0n:
      {==}
    case 1n+p 1n+q:
      le.lt(p, q)

# past the limit: refused for the size, whatever the octets within it hold
law limited:
  for over: Bool
  for +m: Nat
  for +body: String
  for +eo: {over == Nat.is_lt(1n+m, N.walked(body)) : Bool}
  {Step.step.over.framing(
      Step.step.lines.long(String.length(String.take(body, 1n+m)),
        String.take(body, 1n+m)),
      Step.step.unended.more(Nat.is_lt(1n+m, String.length(body)),
        String.take(body, 1n+m)))
    == why(over, O.long(R.state(body)), Nat.is_lt(1n+m, String.length(body)),
      E.over(R.state(body))) : Maybe<&2, U32>}

def limited(over, m, body, eo):
  match over:
    case True{}:
      +w = String.take(body, 1n+m)
      +past = {Equal.sym(Bool, True{}, Nat.is_lt(1n+m, N.walked(body)), eo)
        : {Nat.is_lt(1n+m, N.walked(body)) == True{} : Bool}}
      +going = {take.going(body, 1n+m, Line.scan.start(), past)
        : {Line.scan.stops(R.state(w)) == False{} : Bool}}
      +nl = {open.long(R.state(w), going) : {O.long(R.state(w)) == False{}
        : Bool}}
      +more = {lt.le(1n+m, N.walked(body), String.length(body), past,
        walked.le(body, Line.scan.start()))
        : {Nat.is_lt(1n+m, String.length(body)) == True{} : Bool}}
      %Equal.sym(Bool, Step.step.lines.long(String.length(w), w), False{},
        Equal.trans(Bool, Step.step.lines.long(String.length(w), w),
          O.long(R.state(w)), False{}, lines.at(w), nl))
        : {Step.step.over.framing(_, Step.step.unended.more(
            Nat.is_lt(1n+m, String.length(body)), w))
          == Some{413} : Maybe<&2, U32>}
      %Equal.sym(Bool, Nat.is_lt(1n+m, String.length(body)), True{}, more)
        : {Step.step.refuse.large(Step.step.unended.more(_, w)) == Some{413}
          : Maybe<&2, U32>}
      %Equal.sym(Bool, Step.step.ended(w), False{},
        Equal.trans(Bool, Step.step.ended(w), E.over(R.state(w)), False{},
          ended.at(w, nl), open.over(R.state(w), going)))
        : {Step.step.refuse.large(Bool.not(_)) == Some{413}
          : Maybe<&2, U32>}
      {==}
    case False{}:
      +w = String.take(body, 1n+m)
      +fits = {Equal.trans(Bool, Nat.is_le(N.walked(body), 1n+m),
        Bool.not(Nat.is_lt(1n+m, N.walked(body))), True{},
        Equal.sym(Bool, Bool.not(Nat.is_lt(1n+m, N.walked(body))),
          Nat.is_le(N.walked(body), 1n+m),
          Lines.not.lt(N.walked(body), 1n+m)),
        Equal.cong(Bool, Bool, v => Bool.not(v),
          Nat.is_lt(1n+m, N.walked(body)), False{},
          Equal.sym(Bool, False{}, Nat.is_lt(1n+m, N.walked(body)), eo)))
        : {Nat.is_le(N.walked(body), 1n+m) == True{} : Bool}}
      +es = {take.same(body, 1n+m, Line.scan.start(), fits)
        : {R.state(w) == R.state(body) : Line.Scan}}
      %Equal.sym(Bool, Step.step.lines.long(String.length(w), w),
        O.long(R.state(w)), lines.at(w))
        : {Step.step.over.framing(_, Step.step.unended.more(
            Nat.is_lt(1n+m, String.length(body)), w))
          == why(False{}, O.long(R.state(body)),
            Nat.is_lt(1n+m, String.length(body)), E.over(R.state(body)))
          : Maybe<&2, U32>}
      %es : {Step.step.over.framing(O.long(R.state(w)),
          Step.step.unended.more(Nat.is_lt(1n+m, String.length(body)), w))
        == why(False{}, O.long(_), Nat.is_lt(1n+m, String.length(body)),
          E.over(_)) : Maybe<&2, U32>}
      limited.long(O.long(R.state(w)), Nat.is_lt(1n+m, String.length(body)), w,
        R.state(w), {==}, {==})

law unlimited:
  for long: Bool
  for +done: Bool
  {Step.step.over.framing(long, False{}) == why(False{}, long, False{}, done)
    : Maybe<&2, U32>}

def unlimited(long, done):
  match long:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: today's refusal of a chunked body is what the machine's state says
law chunks:
  for most: Nat
  for +body: String
  {Step.step.over.chunks(most, body) == said(most, body) : Maybe<&2, U32>}

def chunks(most, body):
  match most:
    case 0n:
      %Equal.sym(Bool, Step.step.lines.long(String.length(body), body),
        O.long(R.state(body)), lines.at(body))
        : {Step.step.over.framing(_, False{}) == said(0n, body)
          : Maybe<&2, U32>}
      unlimited(O.long(R.state(body)), E.over(R.state(body)))
    case 1n+ +m:
      %Equal.sym(String, Http.octs.take(body, 1n+m), String.take(body, 1n+m),
        L1.octs_take(body, 1n+m))
        : {Step.step.over.framing(
            Step.step.lines.long(String.length(_), _),
            Step.step.unended.more(Http.octs.has(body, 2n+m), _))
          == said(1n+m, body) : Maybe<&2, U32>}
      %Equal.sym(Bool, Http.octs.has(body, 2n+m),
        Nat.is_lt(1n+m, String.length(body)),
        Equal.trans(Bool, Http.octs.has(body, 2n+m),
          Nat.is_le(2n+m, String.length(body)),
          Nat.is_lt(1n+m, String.length(body)), Lines.has.le(body, 2n+m),
          le.lt(1n+m, String.length(body))))
        : {Step.step.over.framing(
            Step.step.lines.long(String.length(String.take(body, 1n+m)),
              String.take(body, 1n+m)),
            Step.step.unended.more(_, String.take(body, 1n+m)))
          == said(1n+m, body) : Maybe<&2, U32>}
      limited(Nat.is_lt(1n+m, N.walked(body)), m, body, {==})
