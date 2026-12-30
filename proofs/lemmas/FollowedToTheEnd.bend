# a request the server knows the end of has all arrived: the frame its body
# is read by has nothing more to come
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../../src/step.bend as Step
import ../../laws/OneOctetPerChar.bend as L1
import ../../laws/ReadStateMatchesWholeText.bend as State
import ./BaseEqualities.bend as M1
import ./ChunksSettled.bend as Settled
import ./CutBackTogether.bend as Cut
import ./NatOrder.bend as M3
import ./TakenFromFront.bend as Taken
import ./WalksOverAppendedText.bend as W

# --- texts that get shorter ---

law lt_pred:
  for g: Nat
  for m: Nat
  for e: {False{} == Nat.is_lt(g, 1n+m) : Bool}
  {False{} == Nat.is_lt(g, m) : Bool}

def lt_pred(g, m, e):
  match g m:
    case 0n _:
      M1.eq.bit.absurd(&2, {False{} == Nat.is_lt(0n, m) : Bool}, e)
    case 1n+h 0n:
      {==}
    case 1n+h 1n+k:
      lt_pred(h, k, e)

# what is as long as a text is as long as its end
law tail_long:
  for x: String
  for +g: Nat
  for +u: String
  for e: {False{} == Nat.is_lt(g, String.length(x ++ u)) : Bool}
  {False{} == Nat.is_lt(g, String.length(u)) : Bool}

def tail_long(x, g, u, e):
  match x:
    case SNil{}:
      e
    case SCon{h, +t}:
      tail_long(t, g, u, lt_pred(g, String.length(t ++ u), e))

# --- a chunk that is there ---

law skip_over:
  for s: String
  for n: Nat
  for +h: Char
  for +t: String
  for e: {Some{SCon{h, t}} == Next.next.skip(n, s) : Maybe<&2, String>}
  {Http.Over{0n, SCon{h, t}} == Http.octs.skip(s, n) : Http.Skip}

def skip_over(s, n, h, t, e):
  match s:
    case SNil{}:
      match n:
        case 0n:
          M1.eq.bit.absurd(&2, {Http.Over{0n, SCon{h, t}} == Http.Short{0n}
            : Http.Skip}, Equal.sym(Bool, True{}, False{},
            Equal.cong(Maybe<&2, String>, Bool,
              m => Bool.not(String.is_empty(Maybe.default(&2, String, m, ""))),
              Some{SCon{h, t}}, Some{""}, e)))
        case 1n+m:
          Taken.none_some({Http.Over{0n, SCon{h, t}} == Http.Short{1n+m}
            : Http.Skip}, SCon{h, t}, e)
    case SCon{+x, +xt}:
      match n:
        case 0n:
          Equal.cong(Maybe<&2, String>, Http.Skip,
            m => Http.Over{0n, Maybe.default(&2, String, m, "")},
            Some{SCon{h, t}}, Some{SCon{x, xt}}, e)
        case 1n+k:
          match k:
            case 0n:
              skip_over(xt, 0n, h, t, e)
            case 1n+j:
              skip_over(xt, 1n+j, h, t, e)

law has_none:
  for s: String
  {Http.octs.has(s, 0n) == True{} : Bool}

def has_none(s):
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

law drop_none:
  for s: String
  {Http.octs.drop(s, 0n) == s : String}

def drop_none(s):
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

# a chunk that was read is ready, and what is after it is the same
law ready:
  for +after: String
  for +n: Nat
  for +u: String
  for +esk: {Http.Over{0n, "\r\n" ++ u} == Http.octs.skip(after, n) : Http.Skip}
  {Http.chunks.ready(after, n) == True{} : Bool}

def ready(after, n, u, esk):
  Equal.trans(Bool, Http.chunks.ready(after, n),
    Settled.crlf_after(0n, "\r\n" ++ u), True{},
    Settled.ready_skip(after, n, 0n, "\r\n" ++ u, esk),
    Equal.cong(Bool, Bool, x => Bool.and(x, True{}), Http.octs.has(u, 0n),
      True{}, has_none(u)))

law past:
  for +after: String
  for +n: Nat
  for +u: String
  for +esk: {Http.Over{0n, "\r\n" ++ u} == Http.octs.skip(after, n) : Http.Skip}
  {Http.octs.drop(after, Nat.add(n, 2n)) == u : String}

def past(after, n, u, esk):
  Equal.trans(String, Http.octs.drop(after, Nat.add(n, 2n)),
    W.sk.drop(Http.octs.skip(after, n), 2n), u,
    W.skip_drop(after, n, 2n),
    Equal.trans(String, W.sk.drop(Http.octs.skip(after, n), 2n),
      W.sk.drop(Http.Over{0n, "\r\n" ++ u}, 2n), u,
      Equal.cong(Http.Skip, String, k => W.sk.drop(k, 2n),
        Http.octs.skip(after, n), Http.Over{0n, "\r\n" ++ u},
        Equal.sym(Http.Skip, Http.Over{0n, "\r\n" ++ u},
          Http.octs.skip(after, n), esk)), drop_none(u)))

# --- the chunks ---

# the text after n octets is no longer than the text
law skip_short:
  for +g: Nat
  for +n: Nat
  for +s: String
  for +v: String
  for t: Taken.Taken(x => Next.next.skip(n, x), s, v)
  for e: {False{} == Nat.is_lt(g, String.length(s)) : Bool}
  {False{} == Nat.is_lt(g, String.length(v)) : Bool}

def skip_short(g, n, s, v, t, e):
  (+a, (w, _k)) = t
  tail_long(a, g, v, Equal.trans(Bool, False{},
    Nat.is_lt(g, String.length(s)), Nat.is_lt(g, String.length(a ++ v)), e,
    Equal.cong(String, Bool, x => Nat.is_lt(g, String.length(x)), s, a ++ v,
      Equal.sym(String, a ++ v, s, w))))

law data_over.read:
  for +g: Nat
  for +n: Nat
  for +after: String
  for +u: String
  for +ev: {Some{"\r\n" ++ u} == Next.next.skip(n, after) : Maybe<&2, String>}
  for ih: {Http.chunks.ended(g, Http.divide(u, "\r\n")) == True{} : Bool}
  {Http.chunks.ended.data(after, n, Http.chunks.ready(after, n),
    cut => Http.chunks.ended(g, cut)) == True{} : Bool}

def data_over.read(g, n, after, u, ev, ih):
  +esk = skip_over(after, n, '\r', "\n" ++ u, ev)
  %Equal.sym(Bool, Http.chunks.ready(after, n), True{},
    ready(after, n, u, esk))
    : {Http.chunks.ended.data(after, n, _, cut => Http.chunks.ended(g, cut))
      == True{} : Bool}
  %Equal.sym(String, Http.octs.drop(after, Nat.add(n, 2n)), u,
    past(after, n, u, esk))
    : {Http.chunks.ended(g, Http.divide(_, "\r\n")) == True{} : Bool}
  ih

law data_over.line:
  for +f: Nat
  for +g: Nat
  for +n: Nat
  for +after: String
  for +left: String
  for +v: String
  for +ev: {Some{v} == Next.next.skip(n, after) : Maybe<&2, String>}
  for there: Bool
  for +et: {there == String.starts_with(v, "\r\n") : Bool}
  for +e: {Some{left} == Next.next.then(Next.next.crlf(v, there),
    x => Next.next.chunks(f, x)) : Maybe<&2, String>}
  for +el: {False{} == Nat.is_lt(g, String.length(after)) : Bool}
  for ih: @+u: String ->
    @e: {Some{left} == Next.next.chunks(f, u) : Maybe<&2, String>} ->
    @el: {False{} == Nat.is_lt(g, String.length(u)) : Bool} ->
    {Http.chunks.ended(g, Http.divide(u, "\r\n")) == True{} : Bool}
  {Http.chunks.ended.data(after, n, Http.chunks.ready(after, n),
    cut => Http.chunks.ended(g, cut)) == True{} : Bool}

def data_over.line(f, g, n, after, left, v, ev, there, et, e, el, ih):
  match there:
    case False{}:
      Taken.none_some({Http.chunks.ended.data(after, n,
        Http.chunks.ready(after, n), cut => Http.chunks.ended(g, cut))
        == True{} : Bool}, left, e)
    case True{}:
      +u = String.drop(v, 2n)
      +back = Cut.sw_back(v, "\r\n", et)
      +ev2 = Equal.trans(Maybe<&2, String>, Some{"\r\n" ++ u}, Some{v},
        Next.next.skip(n, after),
        Equal.cong(String, Maybe<&2, String>, x => Some{x}, "\r\n" ++ u, v,
          back), ev)
      data_over.read(g, n, after, u, ev2, ih(u, e, tail_long("\r\n", g, u,
        skip_short(g, n, after, "\r\n" ++ u,
          Taken.skip_taken(n, after, "\r\n" ++ u, ev2), el))))

law data_over:
  for +f: Nat
  for +g: Nat
  for +n: Nat
  for +after: String
  for +left: String
  for m: Maybe<&2, String>
  for +em: {m == Next.next.skip(n, after) : Maybe<&2, String>}
  for +e: {Some{left} == Next.next.then(Next.next.then(m,
    x => Next.next.line(x)), x => Next.next.chunks(f, x)) : Maybe<&2, String>}
  for +el: {False{} == Nat.is_lt(g, String.length(after)) : Bool}
  for ih: @+u: String ->
    @e: {Some{left} == Next.next.chunks(f, u) : Maybe<&2, String>} ->
    @el: {False{} == Nat.is_lt(g, String.length(u)) : Bool} ->
    {Http.chunks.ended(g, Http.divide(u, "\r\n")) == True{} : Bool}
  {Http.chunks.ended.data(after, n, Http.chunks.ready(after, n),
    cut => Http.chunks.ended(g, cut)) == True{} : Bool}

def data_over(f, g, n, after, left, m, em, e, el, ih):
  match m:
    case None{}:
      Taken.none_some({Http.chunks.ended.data(after, n,
        Http.chunks.ready(after, n), cut => Http.chunks.ended(g, cut))
        == True{} : Bool}, left, e)
    case Some{+v}:
      data_over.line(f, g, n, after, left, v, em,
        String.starts_with(v, "\r\n"), {==}, e, el, ih)

# the last chunk's blank line ends its trailer section
law trailer_over:
  for +after: String
  for +left: String
  for there: Bool
  for +et: {there == String.starts_with(after, "\r\n") : Bool}
  for e: {Some{left} == Next.next.crlf(after, there) : Maybe<&2, String>}
  {Http.chunks.trailer(after) == True{} : Bool}

def trailer_over(after, left, there, et, e):
  match there:
    case False{}:
      Taken.none_some({Http.chunks.trailer(after) == True{} : Bool}, left, e)
    case True{}:
      Equal.cong(Bool, Bool, x => Bool.or(x,
        String.contains(after, "\r\n\r\n")), String.starts_with(after, "\r\n"),
        True{}, Equal.sym(Bool, True{}, String.starts_with(after, "\r\n"), et))

law chunk_over:
  for +f: Nat
  for +g: Nat
  for n: Nat
  for +after: String
  for +left: String
  for +e: {Some{left} == Next.next.chunk(n, after, x => Next.next.chunks(f, x))
    : Maybe<&2, String>}
  for +el: {False{} == Nat.is_lt(g, String.length(after)) : Bool}
  for ih: @+u: String ->
    @e: {Some{left} == Next.next.chunks(f, u) : Maybe<&2, String>} ->
    @el: {False{} == Nat.is_lt(g, String.length(u)) : Bool} ->
    {Http.chunks.ended(g, Http.divide(u, "\r\n")) == True{} : Bool}
  {Http.chunks.ended.size(after, n, Nat.is_eq(n, 0n),
    cut => Http.chunks.ended(g, cut)) == True{} : Bool}

def chunk_over(f, g, n, after, left, e, el, ih):
  match n:
    case 0n:
      trailer_over(after, left, String.starts_with(after, "\r\n"), {==}, e)
    case 1n+m:
      +k = {1n+m : Nat}
      data_over(f, g, k, after, left, Next.next.skip(k, after), {==}, e, el, ih)

law size_over:
  for +f: Nat
  for +g: Nat
  for +before: String
  for +after: String
  for +left: String
  for ok: Bool
  for +eo: {ok == Next.next.plain(before) : Bool}
  for +e: {Some{left} == Next.next.size(ok, before, after,
    x => Next.next.chunks(f, x)) : Maybe<&2, String>}
  for +el: {False{} == Nat.is_lt(g, String.length(after)) : Bool}
  for ih: @+u: String ->
    @e: {Some{left} == Next.next.chunks(f, u) : Maybe<&2, String>} ->
    @el: {False{} == Nat.is_lt(g, String.length(u)) : Bool} ->
    {Http.chunks.ended(g, Http.divide(u, "\r\n")) == True{} : Bool}
  {Http.chunks.ended.hex(before, after, Http.hex.well(Http.chunks.token(before)),
    cut => Http.chunks.ended(g, cut)) == True{} : Bool}

def size_over(f, g, before, after, left, ok, eo, e, el, ih):
  match ok:
    case False{}:
      Taken.none_some({Http.chunks.ended.hex(before, after,
        Http.hex.well(Http.chunks.token(before)),
        cut => Http.chunks.ended(g, cut)) == True{} : Bool}, left, e)
    case True{}:
      +digits = Http.hex.digits(before)
      +well = Http.hex.well(Http.chunks.token(before))
      %Equal.sym(Bool, well, True{}, M1.eq.and.right(digits, well,
        Equal.sym(Bool, True{}, Bool.and(digits, well), eo)))
        : {Http.chunks.ended.hex(before, after, _,
          cut => Http.chunks.ended(g, cut)) == True{} : Bool}
      chunk_over(f, g, Http.hexlen(before), after, left, e, el, ih)

law cut_over:
  for +f: Nat
  for +g: Nat
  for +s: String
  for +left: String
  for c: Http.Cut
  for +ec: {c == Http.divide(s, "\r\n") : Http.Cut}
  for +e: {Some{left} == Next.next.sized(c, x => Next.next.chunks(f, x))
    : Maybe<&2, String>}
  for +el: {False{} == Nat.is_lt(1n+g, String.length(s)) : Bool}
  for ih: @+u: String ->
    @e: {Some{left} == Next.next.chunks(f, u) : Maybe<&2, String>} ->
    @el: {False{} == Nat.is_lt(g, String.length(u)) : Bool} ->
    {Http.chunks.ended(g, Http.divide(u, "\r\n")) == True{} : Bool}
  {Http.chunks.ended.at(c, cut => Http.chunks.ended(g, cut)) == True{} : Bool}

def cut_over(f, g, s, left, c, ec, e, el, ih):
  match c:
    case Http.NoCut{}:
      Taken.none_some({False{} == True{} : Bool}, left, e)
    case Http.Cut{+before, +after}:
      size_over(f, g, before, after, left, Next.next.plain(before), {==}, e,
        lt_pred(g, String.length(after), tail_long(before, 1n+g,
          "\r\n" ++ after, Equal.trans(Bool, False{},
            Nat.is_lt(1n+g, String.length(s)),
            Nat.is_lt(1n+g, String.length(before ++ ("\r\n" ++ after))), el,
            Equal.cong(String, Bool, x => Nat.is_lt(1n+g, String.length(x)), s,
              before ++ ("\r\n" ++ after),
              Equal.sym(String, before ++ ("\r\n" ++ after), s,
                Cut.whole(s, "\r\n", before, after, ec)))))), ih)

# a chunked body that was read to its end has ended, for a walk that may take
# as many steps as the text is long
law chunks_over:
  for f: Nat
  for g: Nat
  for +s: String
  for +left: String
  for +e: {Some{left} == Next.next.chunks(f, s) : Maybe<&2, String>}
  for +el: {False{} == Nat.is_lt(g, String.length(s)) : Bool}
  {Http.chunks.ended(g, Http.divide(s, "\r\n")) == True{} : Bool}

def chunks_over(f, g, s, left, e, el):
  match f g:
    case 0n _:
      Taken.none_some({Http.chunks.ended(g, Http.divide(s, "\r\n")) == True{}
        : Bool}, left, e)
    case 1n+_f 0n:
      match s:
        case SNil{}:
          Taken.none_some({False{} == True{} : Bool}, left, e)
        case SCon{h, t}:
          M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, el)
    case 1n++k 1n++j:
      cut_over(k, j, s, left, Http.divide(s, "\r\n"), {==}, e, el,
        +u => +e2 => +l2 => chunks_over(k, j, u, left, e2, l2))

# --- a body has all arrived ---

law skip_have.arm:
  for n: Nat
  for +s: String
  for +left: String
  for e: {Some{left} == Next.next.skip(n, s) : Maybe<&2, String>}
  {Nat.is_lt(String.length(s), n) == False{} : Bool}

def skip_have.arm(n, s, left, e):
  match n s:
    case 0n s:
      M3.lt_zero(String.length(s))
    case 1n+m SNil{}:
      Taken.none_some({Nat.is_lt(0n, 1n+m) == False{} : Bool}, left, e)
    case 1n+m SCon{_h, +t}:
      skip_have.arm(m, t, left, e)

law skip_have:
  for +n: Nat
  for +s: String
  for +left: String
  for e: {Some{left} == Next.next.skip(n, s) : Maybe<&2, String>}
  {Nat.is_ge(Http.octs.len(s), n) == True{} : Bool}

def skip_have(n, s, left, e):
  %Equal.sym(Nat, Http.octs.len(s), String.length(s), L1.octs_len(s))
    : {Nat.is_ge(_, n) == True{} : Bool}
  Equal.trans(Bool, Nat.is_ge(String.length(s), n),
    Bool.not(Nat.is_lt(String.length(s), n)), True{},
    M3.ge_not_lt(String.length(s), n),
    Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_lt(String.length(s), n),
      False{}, skip_have.arm(n, s, left, e)))

law length_over:
  for l: Http.Length
  for +s: String
  for +left: String
  for e: {Some{left} == Next.next.length(l, s) : Maybe<&2, String>}
  {Step.step.settled(Http.hear.body(Step.step.frame.len(l), s)) == True{}
    : Bool}

def length_over(l, s, left, e):
  match l:
    case Http.NoLength{}:
      {==}
    case Http.Length{+n}:
      skip_have(n, s, left, e)
    case Http.BadLength{}:
      {==}

law coded_over:
  for te: Http.Coding
  for one: Bool
  for +most: Nat
  for +s: String
  for +left: String
  for +e: {Some{left} == Next.next.coded(te, one, most, s) : Maybe<&2, String>}
  {Step.step.settled(Http.hear.body(Step.step.frame.te(te, []), s)) == True{}
    : Bool}

def coded_over(te, one, most, s, left, e):
  match te one:
    case Http.ByChunks{} True{}:
      +w = Http.walk(String.length(s), s)
      Equal.cong(Bool, Bool, x => Bool.or(x, Step.step.torn.walk(w)),
        Http.walk.done(w), True{},
        Equal.trans(Bool, Http.walk.done(w),
          Http.chunks.ended(String.length(s), Http.divide(s, "\r\n")), True{},
          State.walk_done(String.length(s), s),
          chunks_over(most, String.length(s), s, left, e,
            Equal.sym(Bool, Nat.is_lt(String.length(s), String.length(s)),
              False{}, M3.lt_self(String.length(s))))))
    case Http.ByChunks{} False{}:
      Taken.none_some({Step.step.settled(Http.hear.body(
        Step.step.frame.te(Http.ByChunks{}, []), s)) == True{} : Bool}, left, e)
    case Http.NoCoding{} _:
      {==}
    case Http.OtherCoding{} _:
      {==}

# the frame these fields give a body has all arrived, when what is after it is
# known
law left_over:
  for codings: List<&2, String>
  for lens: List<&2, String>
  for +most: Nat
  for +s: String
  for +left: String
  for +e: {Some{left} == Next.next.left(codings, lens, most, s) : Maybe<&2, String>}
  {Step.step.settled(Http.hear.body(Step.step.frame(Http.coding.read(codings),
    lens), s)) == True{} : Bool}

def left_over(codings, lens, most, s, left, e):
  match codings:
    case []:
      match lens:
        case []:
          {==}
        case +n <> ns:
          match ns:
            case []:
              length_over(Http.clen.read([n]), s, left, e)
            case +m <> +ms:
              Taken.none_some({Step.step.settled(Http.hear.body(
                Step.step.frame(Http.NoCoding{}, n <> m <> ms), s)) == True{}
                : Bool}, left, e)
    case +c <> +cs:
      match cs lens:
        case Nil{} Nil{}:
          coded_over(Http.coding.read([c]),
            String.eq(String.to_lower(c), "chunked"), most, s, left, e)
        case Nil{} +n <> +ns:
          Taken.none_some({Step.step.settled(Http.hear.body(Step.step.frame(
            Http.coding.read([c]), n <> ns), s)) == True{} : Bool}, left, e)
        case +d <> +ds +lens:
          Taken.none_some({Step.step.settled(Http.hear.body(Step.step.frame(
            Http.coding.read(c <> d <> ds), lens), s)) == True{} : Bool}, left,
            e)
