# proofs of laws/RequestReadUntilWhole.bend
import Base
import ./lemmas/LoopsAreWalks.bend as L
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../laws/RequestReadUntilWhole.bend as Laws
import ../laws/ReadStateMatchesWholeText.bend as State
import ../laws/defs/ChunksReachLast.bend as Last
import ../laws/defs/RequestsArriving.bend as Arr
import ./ChunkedBodyNeedsLastChunk.bend as PChunks
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/ChunksSettled.bend as Settled
import ./lemmas/NatOrder.bend as M3
import ./lemmas/WalksOverAppendedText.bend as W

# --- the state, receive by receive ---

law more_at:
  for +a: String
  for +b: String
  for c: Http.Cut
  for ec: {c == Http.divide(a, "\r\n\r\n") : Http.Cut}
  {Step.step.wait.more(Step.step.wait.at(a, Http.ask.open(c)), b)
    == Step.step.wait.of(a ++ b) : Step.Wait}

def more_at(a, b, c, ec):
  match c:
    case Http.NoCut{}:
      {==}
    case Http.Cut{+before, +after}:
      +f = Step.step.frame.head(Http.head.fault(Http.head.open(before)),
        String.lines(Http.head.open(before)))
      Equal.trans(Step.Wait,
        Step.Body{Http.hear.more(Http.hear.body(f, after), b)},
        Step.Body{Http.hear.body(f, after ++ b)}, Step.step.wait.of(a ++ b),
        Equal.cong(Http.Hear, Step.Wait, h => Step.Body{h},
          Http.hear.more(Http.hear.body(f, after), b),
          Http.hear.body(f, after ++ b),
          Equal.sym(Http.Hear, Http.hear.body(f, after ++ b),
            Http.hear.more(Http.hear.body(f, after), b),
            W.hm.body(f, after, b))),
        Equal.sym(Step.Wait, Step.step.wait.of(a ++ b),
          Step.Body{Http.hear.body(f, after ++ b)},
          Equal.cong(Http.Cut, Step.Wait, x => Step.step.wait.at(a ++ b,
            Http.ask.open(x)),
            Http.divide(a ++ b, "\r\n\r\n"), Http.Cut{before, after ++ b},
            Settled.cut_more(a, "\r\n\r\n", b, before, after, ec))))

def Laws.wait_more(a, b):
  more_at(a, b, Http.divide(a, "\r\n\r\n"), {==})

# --- a settled body reads the same with more text after it ---

# a chunked request as one reading of its chunks
def told(
  method: String,
  target: String,
  headers: List<&2, Http.Header>,
  r: Settled.Read
) -> Http.Request:
  match r:
    case Settled.No{why}:
      Http.Bad{why}
    case Settled.Yes{body}:
      Http.Request{method, target, headers, body}

law chunks_told.of:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for +body: String
  for m: Maybe<&2, String>
  {Http.ask.chunked(method, target, hs, body, m)
    == told(method, target, hs, Settled.both(m, Http.dechunk(body)))
    : Http.Request}

def chunks_told.of(_method, _target, _hs, _body, m):
  match m:
    case None{}:
      {==}
    case Some{why}:
      {==}

law chunks_told:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +body: String
  {Http.ask.chunks(method, target, hs, body)
    == told(method, target, hs, Settled.read(String.length(body),
      Http.divide(body, "\r\n"))) : Http.Request}

def chunks_told(method, target, hs, body):
  +k = String.length(body)
  +c = Http.divide(body, "\r\n")
  Equal.trans(Http.Request, Http.ask.chunks(method, target, hs, body),
    told(method, target, hs, Settled.both(Http.chunks.scan(k, c),
      Http.chunks(k, c))),
    told(method, target, hs, Settled.read(k, c)),
    Equal.trans(Http.Request, Http.ask.chunks(method, target, hs, body),
      told(method, target, hs, Settled.both(Http.chunks.scan(k, c),
        Http.dechunk(body))),
      told(method, target, hs, Settled.both(Http.chunks.scan(k, c),
        Http.chunks(k, c))),
      chunks_told.of(method, target, hs, body, Http.chunks.scan(k, c)),
      Equal.cong(String, Http.Request,
        x => told(method, target, hs,
          Settled.both(Http.chunks.scan(k, c), x)),
        Http.dechunk(body), Http.chunks(k, c), L.dechunk(body))),
    Equal.cong(Settled.Read, Http.Request, r => told(method, target, hs, r),
      Settled.both(Http.chunks.scan(k, c), Http.chunks(k, c)),
      Settled.read(k, c), Settled.read_is(k, c)))

law chunks_final:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +body: String
  for +b: String
  for e: {True{} == Step.step.over(Http.walk(String.length(body), body))
    : Bool}
  {Http.ask.chunks(method, target, hs, body ++ b)
    == Http.ask.chunks(method, target, hs, body) : Http.Request}

def chunks_final(method, target, hs, body, b, e):
  +k = String.length(body)
  +long = Settled.read(String.length(body ++ b), Http.divide(body ++ b, "\r\n"))
  +now = Settled.read(k, Http.divide(body, "\r\n"))
  +same = Equal.trans(Settled.Read, long,
    Settled.read(Nat.add(k, String.length(b)), Http.divide(body ++ b, "\r\n")),
    now,
    Equal.cong(Nat, Settled.Read,
      n => Settled.read(n, Http.divide(body ++ b, "\r\n")),
      String.length(body ++ b), Nat.add(k, String.length(b)),
      W.len_app(body, b)),
    Settled.settled(k, String.length(b), body, b, e))
  Equal.trans(Http.Request, Http.ask.chunks(method, target, hs, body ++ b),
    told(method, target, hs, long), Http.ask.chunks(method, target, hs, body),
    chunks_told(method, target, hs, body ++ b),
    Equal.trans(Http.Request, told(method, target, hs, long),
      told(method, target, hs, now), Http.ask.chunks(method, target, hs, body),
      Equal.cong(Settled.Read, Http.Request, r => told(method, target, hs, r),
        long, now, same),
      Equal.sym(Http.Request, Http.ask.chunks(method, target, hs, body),
        told(method, target, hs, now),
        chunks_told(method, target, hs, body))))

law lt_grows:
  for x: Nat
  for +y: Nat
  for n: Nat
  for e: {Nat.is_lt(x, n) == False{} : Bool}
  {Nat.is_lt(Nat.add(x, y), n) == False{} : Bool}

def lt_grows(x, y, n, e):
  match x n:
    case 0n 0n:
      M3.lt_zero(y)
    case 0n 1n+m:
      M1.eq.bit.absurd(&2, {Nat.is_lt(y, 1n+m) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case 1n+p 0n:
      {==}
    case 1n+p 1n+m:
      lt_grows(p, y, m, e)

law sized_final:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +n: Nat
  for +body: String
  for +b: String
  for +e: {Nat.is_lt(Http.octs.len(body), n) == False{} : Bool}
  {Http.ask.clen(method, target, hs, n, body ++ b)
    == Http.ask.clen(method, target, hs, n, body) : Http.Request}

def sized_final(method, target, hs, n, body, b, e):
  +long = Equal.trans(Bool, Nat.is_lt(Http.octs.len(body ++ b), n),
    Nat.is_lt(Nat.add(Http.octs.len(body), Http.octs.len(b)), n), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, n), Http.octs.len(body ++ b),
      Nat.add(Http.octs.len(body), Http.octs.len(b)), W.u8len_app(body, b)),
    lt_grows(Http.octs.len(body), Http.octs.len(b), n, e))
  %Equal.sym(Bool, Nat.is_lt(Http.octs.len(body ++ b), n), False{}, long)
    : {Http.ask.short(method, target, hs, n, body ++ b, _)
      == Http.ask.clen(method, target, hs, n, body) : Http.Request}
  %Equal.sym(Bool, Nat.is_lt(Http.octs.len(body), n), False{}, e)
    : {Http.Request{method, target, hs, Http.octs.take(body ++ b, n)}
      == Http.ask.short(method, target, hs, n, body, _) : Http.Request}
  Equal.cong(String, Http.Request, x => Http.Request{method, target, hs, x},
    Http.octs.take(body ++ b, n), Http.octs.take(body, n),
    Settled.take_app(body, b, n, Equal.sym(Bool,
      Nat.is_lt(Http.octs.len(body), n), False{}, e)))

# --- the frame waited for is the frame the request is read by ---

law len_final:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for l: Http.Length
  for +body: String
  for +b: String
  for e: {True{} == Step.step.settled(Http.hear.body(Step.step.frame.len(l),
    body)) : Bool}
  {Http.ask.len(method, target, hs, l, body ++ b)
    == Http.ask.len(method, target, hs, l, body) : Http.Request}

def len_final(method, target, hs, l, body, b, e):
  match l:
    case Http.NoLength{}:
      {==}
    case Http.Length{+n}:
      +lt = Nat.is_lt(Http.octs.len(body), n)
      sized_final(method, target, hs, n, body, b,
        M1.eq.not.true(lt, Equal.trans(Bool, Bool.not(lt),
          Nat.is_ge(Http.octs.len(body), n), True{},
          Equal.sym(Bool, Nat.is_ge(Http.octs.len(body), n), Bool.not(lt),
            M3.ge_not_lt(Http.octs.len(body), n)),
          Equal.sym(Bool, True{}, Nat.is_ge(Http.octs.len(body), n), e))))
    case Http.BadLength{}:
      {==}

law clash_final:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +body: String
  for +b: String
  for present: Bool
  for e: {True{} == Step.step.settled(Http.hear.body(Step.step.frame.clash(
    present), body)) : Bool}
  {Http.ask.te.clash(method, target, hs, body ++ b, present)
    == Http.ask.te.clash(method, target, hs, body, present) : Http.Request}

def clash_final(method, target, hs, body, b, present, e):
  match present:
    case True{}:
      {==}
    case False{}:
      chunks_final(method, target, hs, body, b, e)

law te_final:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for te: Http.Coding
  for +lens: List<&2, String>
  for +body: String
  for +b: String
  for e: {True{} == Step.step.settled(Http.hear.body(Step.step.frame.te(te,
    lens), body)) : Bool}
  {Http.ask.te(method, target, hs, te, lens, body ++ b)
    == Http.ask.te(method, target, hs, te, lens, body) : Http.Request}

def te_final(method, target, hs, te, lens, body, b, e):
  match te:
    case Http.NoCoding{}:
      len_final(method, target, hs, Http.clen.read(lens), body, b, e)
    case Http.ByChunks{}:
      clash_final(method, target, hs, body, b, Http.clen.any(lens), e)
    case Http.OtherCoding{}:
      {==}

law frame_final:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +te: Http.Coding
  for +lens: List<&2, String>
  for +body: String
  for +b: String
  for ok: Bool
  for e: {True{} == Step.step.settled(Http.hear.body(Step.step.frame.agree(te,
    lens, ok), body)) : Bool}
  {Http.ask.agree(method, target, hs, te, lens, body ++ b, ok)
    == Http.ask.agree(method, target, hs, te, lens, body, ok) : Http.Request}

def frame_final(method, target, hs, te, lens, body, b, ok, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      te_final(method, target, hs, te, lens, body, b, e)

# --- the head around it ---

# whatever target and fields the request is handed on with
law aimed_final:
  for +method: String
  for aimed: Http.Aimed
  for +ls: List<&2, String>
  for +body: String
  for +b: String
  for e: {True{} == Step.step.settled(Http.hear.body(Step.step.frame(
    Http.head.coding(ls), Http.head.values(ls,
    "content-length")), body)) : Bool}
  {Http.ask.aimed(method, aimed, ls, body ++ b)
    == Http.ask.aimed(method, aimed, ls, body) : Http.Request}

def aimed_final(method, aimed, ls, body, b, e):
  match aimed:
    case Http.Aimed{target, hs}:
      +lens = Http.head.values(ls, "content-length")
      frame_final(method, target, hs, Http.head.coding(ls), lens, body, b,
        Http.clen.agree(lens), e)

law origin_final:
  for +method: String
  for +target: String
  for +ls: List<&2, String>
  for +body: String
  for +b: String
  for ok: Bool
  for e: {True{} == Step.step.settled(Http.hear.body(Step.step.frame(
    Http.head.coding(ls), Http.head.values(ls,
    "content-length")), body)) : Bool}
  {Http.ask.origin(method, target, ls, body ++ b, ok)
    == Http.ask.origin(method, target, ls, body, ok) : Http.Request}

def origin_final(method, target, ls, body, b, ok, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      aimed_final(method, Http.target.taken(Http.target.origin(target), method,
        target, Http.head.list(ls)), ls, body, b, e)

law parts_final:
  for ps: List<&2, String>
  for +ls: List<&2, String>
  for +body: String
  for +b: String
  for e: {True{} == Step.step.settled(Http.hear.body(Step.step.frame(
    Http.head.coding(ls), Http.head.values(ls,
    "content-length")), body)) : Bool}
  {Http.ask.parts(ps, ls, body ++ b) == Http.ask.parts(ps, ls, body)
    : Http.Request}

def parts_final(ps, ls, body, b, e):
  match ps:
    case []:
      {==}
    case +m <> rest:
      match rest:
        case []:
          {==}
        case +t <> ver:
          origin_final(m, t, ls, body, b,
            Http.target.form(m, t, Http.target.origin(t)), e)

law head_final:
  for +ls: List<&2, String>
  for +body: String
  for +b: String
  for e: {True{} == Step.step.settled(Http.hear.body(Step.step.frame(
    Http.head.coding(Http.head.rest(ls)), Http.head.values(Http.head.rest(ls),
    "content-length")), body)) : Bool}
  {Http.ask.head(ls, body ++ b) == Http.ask.head(ls, body) : Http.Request}

def head_final(ls, body, b, e):
  match ls:
    case []:
      {==}
    case +h <> +t:
      parts_final(String.split(h, ' '), t, body, b, e)

# a head that is refused is refused whatever its body is
law sound_final:
  for fault: Maybe<&2, String>
  for +ls: List<&2, String>
  for +body: String
  for +b: String
  for e: {True{} == Step.step.settled(Http.hear.body(Step.step.frame.head(fault,
    ls), body)) : Bool}
  {Http.ask.sound(fault, ls, body ++ b) == Http.ask.sound(fault, ls, body)
    : Http.Request}

def sound_final(fault, ls, body, b, e):
  match fault:
    case Some{why}:
      {==}
    case None{}:
      head_final(ls, body, b, e)

law final_at:
  for +a: String
  for +b: String
  for c: Http.Cut
  for +ec: {c == Http.divide(a, "\r\n\r\n") : Http.Cut}
  for e: {True{} == Step.step.wait.done(Step.step.wait.at(a, Http.ask.open(c))) : Bool}
  {Http.ask(a ++ b) == Http.ask.cut(Http.ask.open(c)) : Http.Request}

def final_at(a, b, c, ec, e):
  match c:
    case Http.NoCut{}:
      M1.eq.bit.absurd(&2, {Http.ask(a ++ b) == Http.ask.cut(Http.NoCut{})
        : Http.Request}, Equal.sym(Bool, True{}, False{}, e))
    case Http.Cut{+before, +after}:
      Equal.trans(Http.Request, Http.ask(a ++ b),
        Http.ask.sound(Http.head.fault(Http.head.open(before)),
          String.lines(Http.head.open(before)),
          after ++ b),
        Http.ask.sound(Http.head.fault(Http.head.open(before)),
          String.lines(Http.head.open(before)), after),
        Equal.cong(Http.Cut, Http.Request, x => Http.ask.cut(Http.ask.open(x)),
          Http.divide(a ++ b, "\r\n\r\n"), Http.Cut{before, after ++ b},
          Settled.cut_more(a, "\r\n\r\n", b, before, after, ec)),
        sound_final(Http.head.fault(Http.head.open(before)),
          String.lines(Http.head.open(before)), after, b,
          e))

def Laws.wait_final(a, b, e):
  final_at(a, b, Http.divide(a, "\r\n\r\n"), {==}, e)

# --- a request that still needs more is not whole ---

law or_true:
  for a: Bool
  {Bool.or(a, True{}) == True{} : Bool}

def or_true(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

law not_false:
  for a: Bool
  for e: {Bool.not(a) == False{} : Bool}
  {a == True{} : Bool}

def not_false(a, e):
  match a:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, True{}, False{}, e)

law or_left:
  for a: Bool
  for b: Bool
  for e: {False{} == Bool.or(a, b) : Bool}
  {a == False{} : Bool}

def or_left(a, b, e):
  match a:
    case True{}:
      Equal.sym(Bool, False{}, True{}, e)
    case False{}:
      {==}

law bad_when:
  for method: String
  for target: String
  for hs: List<&2, Http.Header>
  for body: String
  for t: Bool
  for m: Maybe<&2, String>
  for e: {PChunks.none(m) == False{} : Bool}
  {Bool.or(Arr.bad(Http.ask.chunked(method, target, hs, body, m)), t)
    == True{} : Bool}

def bad_when(_method, _target, _hs, _body, t, m, e):
  match m:
    case Some{why}:
      {==}
    case None{}:
      M1.eq.bit.absurd(&2, {t == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))

law chunks_open.when:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +body: String
  for whole: Bool
  for +ew: {whole == Last.whole(body) : Bool}
  for +ed: {Http.chunks.ended(String.length(body), Http.divide(body, "\r\n"))
    == False{} : Bool}
  {Bool.or(Arr.bad(Http.ask.chunks(method, target, hs, body)),
    Arr.trailing.body(body)) == True{} : Bool}

def chunks_open.when(method, target, hs, body, whole, ew, ed):
  match whole:
    case False{}:
      bad_when(method, target, hs, body, Arr.trailing.body(body),
        Http.chunks.scan(String.length(body), Http.divide(body, "\r\n")),
        PChunks.scan_is(body, False{}, ew))
    case True{}:
      +bad = Arr.bad(Http.ask.chunks(method, target, hs, body))
      +ended = Http.chunks.ended(String.length(body), Http.divide(body, "\r\n"))
      %ew : {Bool.or(bad, Bool.and(_, Bool.not(ended))) == True{} : Bool}
      %Equal.sym(Bool, ended, False{}, ed)
        : {Bool.or(bad, Bool.not(_)) == True{} : Bool}
      or_true(bad)

law chunks_open:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +body: String
  for e: {False{} == Step.step.over(Http.walk(String.length(body), body))
    : Bool}
  {Bool.or(Arr.bad(Http.ask.chunks(method, target, hs, body)),
    Arr.trailing.body(body)) == True{} : Bool}

def chunks_open(method, target, hs, body, e):
  +k = String.length(body)
  +w = Http.walk(k, body)
  +ended = Http.chunks.ended(k, Http.divide(body, "\r\n"))
  chunks_open.when(method, target, hs, body, Last.whole(body), {==},
    Equal.trans(Bool, ended, Http.walk.done(w), False{},
      Equal.sym(Bool, Http.walk.done(w), ended, State.walk_done(k, body)),
      or_left(Http.walk.done(w), Step.step.torn.walk(w), e)))

law sized_open:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +n: Nat
  for +body: String
  for +t: Bool
  for e: {False{} == Nat.is_ge(Http.octs.len(body), n) : Bool}
  {Bool.or(Arr.bad(Http.ask.clen(method, target, hs, n, body)), t) == True{}
    : Bool}

def sized_open(method, target, hs, n, body, t, e):
  +lt = Nat.is_lt(Http.octs.len(body), n)
  Equal.cong(Bool, Bool,
    s => Bool.or(Arr.bad(Http.ask.short(method, target, hs, n, body, s)), t),
    lt, True{},
    not_false(lt, Equal.trans(Bool, Bool.not(lt),
      Nat.is_ge(Http.octs.len(body), n), False{},
      Equal.sym(Bool, Nat.is_ge(Http.octs.len(body), n), Bool.not(lt),
        M3.ge_not_lt(Http.octs.len(body), n)),
      Equal.sym(Bool, False{}, Nat.is_ge(Http.octs.len(body), n), e))))

law len_open:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for l: Http.Length
  for +body: String
  for +t: Bool
  for e: {False{} == Step.step.settled(Http.hear.body(Step.step.frame.len(l),
    body)) : Bool}
  {Bool.or(Arr.bad(Http.ask.len(method, target, hs, l, body)), t) == True{}
    : Bool}

def len_open(method, target, hs, l, body, t, e):
  match l:
    case Http.NoLength{}:
      M1.eq.bit.absurd(&2, {t == True{} : Bool}, e)
    case Http.Length{+n}:
      sized_open(method, target, hs, n, body, t, e)
    case Http.BadLength{}:
      {==}

law clash_open:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +body: String
  for present: Bool
  for e: {False{} == Step.step.settled(Http.hear.body(Step.step.frame.clash(
    present), body)) : Bool}
  {Bool.or(Arr.bad(Http.ask.te.clash(method, target, hs, body, present)),
    Arr.trailing.body(body)) == True{} : Bool}

def clash_open(method, target, hs, body, present, e):
  match present:
    case True{}:
      {==}
    case False{}:
      chunks_open(method, target, hs, body, e)

law te_open:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for te: Http.Coding
  for +lens: List<&2, String>
  for +body: String
  for e: {False{} == Step.step.settled(Http.hear.body(Step.step.frame.te(te,
    lens), body)) : Bool}
  {Bool.or(Arr.bad(Http.ask.te(method, target, hs, te, lens, body)),
    Arr.trailing.body(body)) == True{} : Bool}

def te_open(method, target, hs, te, lens, body, e):
  match te:
    case Http.NoCoding{}:
      len_open(method, target, hs, Http.clen.read(lens), body,
        Arr.trailing.body(body), e)
    case Http.ByChunks{}:
      clash_open(method, target, hs, body, Http.clen.any(lens), e)
    case Http.OtherCoding{}:
      {==}

law frame_open:
  for +method: String
  for +target: String
  for +hs: List<&2, Http.Header>
  for +te: Http.Coding
  for +lens: List<&2, String>
  for +body: String
  for ok: Bool
  for e: {False{} == Step.step.settled(Http.hear.body(Step.step.frame.agree(te,
    lens, ok), body)) : Bool}
  {Bool.or(Arr.bad(Http.ask.agree(method, target, hs, te, lens, body, ok)),
    Arr.trailing.body(body)) == True{} : Bool}

def frame_open(method, target, hs, te, lens, body, ok, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      te_open(method, target, hs, te, lens, body, e)

# as much for a body not all there
law aimed_open:
  for +method: String
  for aimed: Http.Aimed
  for +ls: List<&2, String>
  for +body: String
  for e: {False{} == Step.step.settled(Http.hear.body(Step.step.frame(
    Http.head.coding(ls), Http.head.values(ls,
    "content-length")), body)) : Bool}
  {Bool.or(Arr.bad(Http.ask.aimed(method, aimed, ls, body)),
    Arr.trailing.body(body)) == True{} : Bool}

def aimed_open(method, aimed, ls, body, e):
  match aimed:
    case Http.Aimed{target, hs}:
      +lens = Http.head.values(ls, "content-length")
      frame_open(method, target, hs, Http.head.coding(ls), lens, body,
        Http.clen.agree(lens), e)

law origin_open:
  for +method: String
  for +target: String
  for +ls: List<&2, String>
  for +body: String
  for ok: Bool
  for e: {False{} == Step.step.settled(Http.hear.body(Step.step.frame(
    Http.head.coding(ls), Http.head.values(ls,
    "content-length")), body)) : Bool}
  {Bool.or(Arr.bad(Http.ask.origin(method, target, ls, body, ok)),
    Arr.trailing.body(body)) == True{} : Bool}

def origin_open(method, target, ls, body, ok, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      aimed_open(method, Http.target.taken(Http.target.origin(target), method,
        target, Http.head.list(ls)), ls, body, e)

law parts_open:
  for ps: List<&2, String>
  for +ls: List<&2, String>
  for +body: String
  for e: {False{} == Step.step.settled(Http.hear.body(Step.step.frame(
    Http.head.coding(ls), Http.head.values(ls,
    "content-length")), body)) : Bool}
  {Bool.or(Arr.bad(Http.ask.parts(ps, ls, body)), Arr.trailing.body(body))
    == True{} : Bool}

def parts_open(ps, ls, body, e):
  match ps:
    case []:
      {==}
    case +m <> rest:
      match rest:
        case []:
          {==}
        case +t <> ver:
          origin_open(m, t, ls, body,
            Http.target.form(m, t, Http.target.origin(t)), e)

law head_open:
  for +ls: List<&2, String>
  for +body: String
  for e: {False{} == Step.step.settled(Http.hear.body(Step.step.frame(
    Http.head.coding(Http.head.rest(ls)), Http.head.values(Http.head.rest(ls),
    "content-length")), body)) : Bool}
  {Bool.or(Arr.bad(Http.ask.head(ls, body)), Arr.trailing.body(body))
    == True{} : Bool}

def head_open(ls, body, e):
  match ls:
    case []:
      {==}
    case +h <> +t:
      parts_open(String.split(h, ' '), t, body, e)

# a head that is refused waits for nothing
law sound_open:
  for fault: Maybe<&2, String>
  for +ls: List<&2, String>
  for +body: String
  for e: {False{} == Step.step.settled(Http.hear.body(Step.step.frame.head(
    fault, ls), body)) : Bool}
  {Bool.or(Arr.bad(Http.ask.sound(fault, ls, body)), Arr.trailing.body(body))
    == True{} : Bool}

def sound_open(fault, ls, body, e):
  match fault:
    case Some{why}:
      {==}
    case None{}:
      head_open(ls, body, e)

law open_at:
  for +a: String
  for c: Http.Cut
  for e: {False{} == Step.step.wait.done(Step.step.wait.at(a,
    Http.ask.open(c))) : Bool}
  {Bool.or(Arr.bad(Http.ask.cut(Http.ask.open(c))), Arr.trailing.of(c)) == True{} : Bool}

def open_at(a, c, e):
  match c:
    case Http.NoCut{}:
      {==}
    case Http.Cut{+before, +after}:
      sound_open(Http.head.fault(Http.head.open(before)),
        String.lines(Http.head.open(before)), after, e)

def Laws.wait_open(a, e):
  open_at(a, Http.divide(a, "\r\n\r\n"), e)

# --- a head that is refused ---

def Laws.refused_head(_raw, before, after, why, e):
  %e : {Step.step.settled(Http.hear.body(Step.step.frame.head(_,
    String.lines(before)), after)) == True{} : Bool}
  {==}

law agreed_other:
  for +lens: List<&2, String>
  for +body: String
  for ok: Bool
  {Step.step.settled(Http.hear.body(Step.step.frame.agree(Http.OtherCoding{},
    lens, ok), body)) == True{} : Bool}

def agreed_other(lens, body, ok):
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def Laws.refused_coding(lens, body):
  agreed_other(lens, body, Http.clen.agree(lens))

def Laws.refused_disagree(te, lens, body, e):
  %e : {Step.step.settled(Http.hear.body(Step.step.frame.agree(te, lens, _),
    body)) == True{} : Bool}
  {==}

def Laws.refused_unread(lens, body, ea, er):
  %ea : {Step.step.settled(Http.hear.body(Step.step.frame.agree(
    Http.NoCoding{}, lens, _), body)) == True{} : Bool}
  %er : {Step.step.settled(Http.hear.body(Step.step.frame.len(_), body))
    == True{} : Bool}
  {==}

def Laws.refused_clash(lens, body, ea, ep):
  %ea : {Step.step.settled(Http.hear.body(Step.step.frame.agree(
    Http.ByChunks{}, lens, _), body)) == True{} : Bool}
  %ep : {Step.step.settled(Http.hear.body(Step.step.frame.clash(_), body))
    == True{} : Bool}
  {==}
