# proofs of laws/HeldRequestIsTheRequest.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../src/held.bend as Held
import ../src/qs.bend as Qs
import ../laws/HeldRequestIsTheRequest.bend as Laws
import ../laws/OneOctetPerChar.bend as L1
import ../laws/defs/HeldRequests.bend as D
import ./OneOctetPerChar.bend as POne
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/NatOrder.bend as M2
import ./lemmas/OctetTakeDrop.bend as M3

# --- what follows from a length given ---

def measured(a: Held.Ahead) -> Bool:
  match a:
    case Held.Measured{_}:
      True{}
    case Held.Alone{}:
      False{}
    case Held.Followed{}:
      False{}

def size.of(a: Held.Ahead) -> Nat:
  match a:
    case Held.Measured{n}:
      n
    case Held.Alone{}:
      0n
    case Held.Followed{}:
      0n

def alone(a: Held.Ahead) -> Bool:
  match a:
    case Held.Alone{}:
      True{}
    case Held.Measured{_}:
      False{}
    case Held.Followed{}:
      False{}

# a head that gives a length does not say something else
law not_measured:
  for -P: Data
  for -n: Nat
  for -a: Held.Ahead
  for e: {Held.Measured{n} == a : Held.Ahead}
  for h: {measured(a) == False{} : Bool}
  P

def not_measured(P, n, a, e, h):
  M1.eq.bit.absurd(&2, P, Equal.sym(Bool, True{}, False{}, Equal.trans(Bool,
    True{}, measured(a), False{},
    Equal.cong(Held.Ahead, Bool, x => measured(x), Held.Measured{n}, a, e), h)))

# the length it gives is the one its fields do
law octets_size:
  for +n: Nat
  for +m: Nat
  for fits: Bool
  for +e: {Held.Measured{n} == Held.held.octets(m, fits) : Held.Ahead}
  {n == m : Nat}

def octets_size(n, m, fits, e):
  match fits:
    case False{}:
      not_measured({n == m : Nat}, n, Held.Followed{}, e, {==})
    case True{}:
      Equal.cong(Held.Ahead, Nat, x => size.of(x), Held.Measured{n},
        Held.Measured{m}, e)

# --- the request ---

law len_same:
  for +m: String
  for +t: String
  for +hs: List<&2, Http.Header>
  for l: Http.Length
  for +after: String
  for +body: String
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.framed(Step.step.frame.len(l))
    : Held.Ahead}
  for e_short: {Nat.is_lt(Http.octs.len(after), n) == False{} : Bool}
  for e_take: {Http.octs.take(after, n) == body : String}
  {Http.Request{m, t, hs, body} == Http.ask.len(m, t, hs, l, after)
    : Http.Request}

def len_same(m, t, hs, l, after, body, n, e, e_short, e_take):
  match l:
    case Http.NoLength{}:
      not_measured({Http.Request{m, t, hs, body} == Http.Request{m, t, hs, ""}
        : Http.Request}, n, Held.Alone{}, e, {==})
    case Http.BadLength{}:
      not_measured({Http.Request{m, t, hs, body} == Http.Bad{Http.clen.bad()}
        : Http.Request}, n, Held.Alone{}, e, {==})
    case Http.Length{+k}:
      %octets_size(n, k, Nat.is_lt(k, 2147483648n), e) :
        {Http.Request{m, t, hs, body} == Http.ask.clen(m, t, hs, _, after)
          : Http.Request}
      %Equal.sym(Bool, Nat.is_lt(Http.octs.len(after), n), False{}, e_short) :
        {Http.Request{m, t, hs, body} == Http.ask.short(m, t, hs, n, after, _)
          : Http.Request}
      %e_take : {Http.Request{m, t, hs, _}
        == Http.Request{m, t, hs, Http.octs.take(after, n)} : Http.Request}
      {==}

law clash_not:
  for b: Bool
  {measured(Held.held.framed(Step.step.frame.clash(b))) == False{} : Bool}

def clash_not(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law te_same:
  for +m: String
  for +t: String
  for +hs: List<&2, Http.Header>
  for te: Http.Coding
  for +lens: List<&2, String>
  for ok: Bool
  for +after: String
  for +body: String
  for +n: Nat
  for +e: {Held.Measured{n}
    == Held.held.framed(Step.step.frame.agree(te, lens, ok)) : Held.Ahead}
  for e_short: {Nat.is_lt(Http.octs.len(after), n) == False{} : Bool}
  for e_take: {Http.octs.take(after, n) == body : String}
  {Http.Request{m, t, hs, body}
    == Http.ask.agree(m, t, hs, te, lens, after, ok) : Http.Request}

def te_same(m, t, hs, te, lens, ok, after, body, n, e, e_short, e_take):
  match te ok:
    case +te False{}:
      not_measured({Http.Request{m, t, hs, body}
        == Http.Bad{"Content-Length values disagree"} : Http.Request}, n,
        Held.Alone{}, e, {==})
    case Http.NoCoding{} True{}:
      len_same(m, t, hs, Http.clen.read(lens), after, body, n, e, e_short,
        e_take)
    case Http.OtherCoding{} True{}:
      not_measured({Http.Request{m, t, hs, body}
        == Http.Bad{"Transfer-Encoding is not chunked"} : Http.Request}, n,
        Held.Alone{}, e, {==})
    case Http.ByChunks{} True{}:
      not_measured({Http.Request{m, t, hs, body}
        == Http.ask.te.clash(m, t, hs, after, Http.clen.any(lens))
        : Http.Request}, n,
        Held.held.framed(Step.step.frame.clash(Http.clen.any(lens))), e,
        clash_not(Http.clen.any(lens)))

# the same, once the target's parts are had
law aimed_same:
  for +m: String
  for aimed: Http.Aimed
  for +ls: List<&2, String>
  for +after: String
  for +body: String
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.framed(Step.step.frame(
    Http.head.coding(ls), Http.head.values(ls, "content-length")))
    : Held.Ahead}
  for e_short: {Nat.is_lt(Http.octs.len(after), n) == False{} : Bool}
  for e_take: {Http.octs.take(after, n) == body : String}
  {D.with(Held.held.aimed(m, aimed), body)
    == Http.ask.aimed(m, aimed, ls, after) : Http.Request}

def aimed_same(m, aimed, ls, after, body, n, e, e_short, e_take):
  match aimed:
    case Http.Aimed{t, hs}:
      +lens = Http.head.values(ls, "content-length")
      te_same(m, t, hs, Http.head.coding(ls), lens, Http.clen.agree(lens),
        after, body, n, e, e_short, e_take)

law origin_same:
  for +m: String
  for +t: String
  for +ls: List<&2, String>
  for ok: Bool
  for +after: String
  for +body: String
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.framed(Step.step.frame(
    Http.head.coding(ls), Http.head.values(ls, "content-length")))
    : Held.Ahead}
  for e_short: {Nat.is_lt(Http.octs.len(after), n) == False{} : Bool}
  for e_take: {Http.octs.take(after, n) == body : String}
  {D.with(Held.held.origin(m, t, ls, ok), body)
    == Http.ask.origin(m, t, ls, after, ok) : Http.Request}

def origin_same(m, t, ls, ok, after, body, n, e, e_short, e_take):
  match ok:
    case False{}:
      {==}
    case True{}:
      aimed_same(m, Http.target.taken(Http.target.origin(t), m, t,
        Http.head.list(ls)), ls, after, body, n, e, e_short, e_take)

law parts_same:
  for ps: List<&2, String>
  for +ls: List<&2, String>
  for +after: String
  for +body: String
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.framed(Step.step.frame(
    Http.head.coding(ls), Http.head.values(ls, "content-length")))
    : Held.Ahead}
  for e_short: {Nat.is_lt(Http.octs.len(after), n) == False{} : Bool}
  for e_take: {Http.octs.take(after, n) == body : String}
  {D.with(Held.held.parts(ps, ls), body) == Http.ask.parts(ps, ls, after)
    : Http.Request}

def parts_same(ps, ls, after, body, n, e, e_short, e_take):
  match ps:
    case []:
      {==}
    case Con{_m, Nil{}}:
      {==}
    case Con{+m, Con{+t, _v}}:
      origin_same(m, t, ls, Http.target.form(m, t, Http.target.origin(t)),
        after, body, n, e, e_short, e_take)

law head_same:
  for ls: List<&2, String>
  for fault: Maybe<&2, String>
  for +after: String
  for +body: String
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.framed(Step.step.frame.head(fault, ls))
    : Held.Ahead}
  for e_short: {Nat.is_lt(Http.octs.len(after), n) == False{} : Bool}
  for e_take: {Http.octs.take(after, n) == body : String}
  {D.with(Held.held.head(ls), body) == Http.ask.sound(fault, ls, after)
    : Http.Request}

def head_same(ls, fault, after, body, n, e, e_short, e_take):
  match ls fault:
    case +ls Some{+why}:
      not_measured({D.with(Held.held.head(ls), body) == Http.Bad{why}
        : Http.Request}, n, Held.Alone{}, e, {==})
    case Nil{} None{}:
      {==}
    case Con{+h, +t} None{}:
      parts_same(String.split(h, ' '), t, after, body, n, e, e_short,
        e_take)

# --- what is left ---

law coded_not:
  for b: Bool
  {measured(Held.held.framed(Step.step.frame.te(Http.coding.of(b), [])))
    == False{} : Bool}

def coded_not(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law length_left:
  for l: Http.Length
  for +after: String
  for +left: String
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.framed(Step.step.frame.len(l))
    : Held.Ahead}
  for e_skip: {Some{left} == Next.next.skip(n, after) : Maybe<&2, String>}
  {Some{left} == Next.next.length(l, after) : Maybe<&2, String>}

def length_left(l, after, left, n, e, e_skip):
  match l:
    case Http.NoLength{}:
      not_measured({Some{left} == None{} : Maybe<&2, String>}, n,
        Held.Alone{}, e, {==})
    case Http.BadLength{}:
      not_measured({Some{left} == None{} : Maybe<&2, String>}, n,
        Held.Alone{}, e, {==})
    case Http.Length{+k}:
      %octets_size(n, k, Nat.is_lt(k, 2147483648n), e) :
        {Some{left} == Next.next.skip(_, after) : Maybe<&2, String>}
      e_skip

law left_same:
  for codings: List<&2, String>
  for lens: List<&2, String>
  for +most: Nat
  for +after: String
  for +left: String
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.framed(Step.step.frame(
    Http.coding.read(codings), lens)) : Held.Ahead}
  for e_skip: {Some{left} == Next.next.skip(n, after) : Maybe<&2, String>}
  {Held.held.left(codings, lens, left)
    == Next.next.left(codings, lens, most, after) : Maybe<&2, String>}

def left_same(codings, lens, most, after, left, n, e, e_skip):
  match codings lens:
    case Nil{} Nil{}:
      not_measured({None{} == Some{after} : Maybe<&2, String>}, n,
        Held.Alone{}, e, {==})
    case Nil{} Con{+v, Nil{}}:
      length_left(Http.clen.read([v]), after, left, n, e, e_skip)
    case Nil{} Con{_v, Con{_w, _vs}}:
      {==}
    case Con{+c, Nil{}} Nil{}:
      not_measured({None{} == Next.next.left([c], [], most, after)
        : Maybe<&2, String>}, n, Held.held.framed(Step.step.frame(
          Http.coding.read([c]), [])), e,
        coded_not(String.eq(Http.coding.final([c], ""), "chunked")))
    case Con{_c, Nil{}} Con{_v, _vs}:
      {==}
    case Con{_c, Con{_d, _cs}} _:
      {==}

law when_same:
  for ok: Bool
  for +old: Bool
  for m: Unit -> Maybe<&2, String>
  for k: Unit -> Maybe<&2, String>
  for e: {m(Unit{}) == k(Unit{}) : Maybe<&2, String>}
  {Next.next.when(ok, old, m) == Next.next.when(ok, old, k) : Next.Next}

def when_same(ok, old, m, k, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      Equal.cong(Maybe<&2, String>, Next.Next, x => Next.next.goes(old, x),
        m(Unit{}), k(Unit{}), e)

law frame_of:
  for +ls: List<&2, String>
  for fault: Maybe<&2, String>
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.framed(Step.step.frame.head(fault, ls))
    : Held.Ahead}
  {Held.Measured{n} == Held.held.framed(Step.step.frame(
    Http.head.coding(Http.head.rest(ls)),
    Http.head.values(Http.head.rest(ls), "content-length"))) : Held.Ahead}

def frame_of(ls, fault, n, e):
  match fault:
    case Some{_why}:
      not_measured({Held.Measured{n} == Held.held.framed(Step.step.frame(
        Http.head.coding(Http.head.rest(ls)),
        Http.head.values(Http.head.rest(ls), "content-length")))
        : Held.Ahead}, n, Held.Alone{}, e, {==})
    case None{}:
      e

law next_same:
  for bad: Bool
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for +left: String
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.ahead(before, ls) : Held.Ahead}
  for e_skip: {Some{left} == Next.next.skip(n, after) : Maybe<&2, String>}
  {Held.held.next(bad, before, ls, left) == Next.next.of(bad, before, ls, after)
    : Next.Next}

def next_same(bad, before, ls, after, left, n, e, e_skip):
  match bad:
    case True{}:
      {==}
    case False{}:
      +version = Http.version.of(Http.first(ls))
      +fields = Http.head.rest(ls)
      +codings = Http.head.values(fields, "transfer-encoding")
      +lens = Http.head.values(fields, "content-length")
      when_same(Bool.and(Next.next.asked(version,
        Http.head.values(fields, "connection")), Next.next.clear(before)),
        String.eq(version, "HTTP/1.0"),
        _u => Held.held.left(codings, lens, left),
        _u => Next.next.left(codings, lens, Next.next.most(), after),
        left_same(codings, lens, Next.next.most(), after, left, n,
          frame_of(ls, Http.head.fault.of(before, ls), n, e), e_skip))

# --- the two together ---

law bad_with:
  for req: Http.Request
  for body: String
  {Step.step.bad(req) == Step.step.bad(D.with(req, body)) : Bool}

def bad_with(req, _body):
  match req:
    case Http.Bad{_}:
      {==}
    case Http.Request{_, _, _, _}:
      {==}

# as many characters as a body has, taken off a text that starts with it
law skip_body:
  for body: String
  for +left: String
  {Some{left} == Next.next.skip(String.length(body), body ++ left)
    : Maybe<&2, String>}

def skip_body(body, left):
  match body:
    case SNil{}:
      {==}
    case SCon{_, t}:
      skip_body(t, left)

law short_body:
  for body: String
  for +left: String
  {Nat.is_lt(String.length(body ++ left), String.length(body)) == False{}
    : Bool}

def short_body(body, left):
  match body:
    case SNil{}:
      M2.lt_zero(String.length(left))
    case SCon{_, t}:
      short_body(t, left)

law whole_same:
  for +before: String
  for +ls: List<&2, String>
  for +body: String
  for +left: String
  for +e: {Held.Measured{String.length(body)} == Held.held.ahead(before, ls)
    : Held.Ahead}
  {Step.Asked{D.with(Held.held.head(ls), body),
      Held.held.next(Step.step.bad(Held.held.head(ls)), before, ls, left)}
    == Step.step.asked.of(Http.ask.lined(before, ls, body ++ left), before, ls,
      body ++ left) : Step.Heard}

def whole_same(before, ls, body, left, e):
  +n = String.length(body)
  +after = body ++ left
  +e_short = Equal.trans(Bool, Nat.is_lt(Http.octs.len(after), n),
    Nat.is_lt(String.length(after), n), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, n), Http.octs.len(after),
      String.length(after), L1.octs_len(after)), short_body(body, left))
  +e_take = Equal.trans(String, Http.octs.take(after, n),
    String.take(after, n), body, L1.octs_take(after, n),
    M3.take_prefix(body, left))
  %head_same(ls, Http.head.fault.of(before, ls), after, body, n, e, e_short,
    e_take) :
    {Step.Asked{D.with(Held.held.head(ls), body),
      Held.held.next(Step.step.bad(Held.held.head(ls)), before, ls, left)}
      == Step.step.asked.of(_, before, ls, after) : Step.Heard}
  %bad_with(Held.held.head(ls), body) :
    {Step.Asked{D.with(Held.held.head(ls), body),
      Held.held.next(Step.step.bad(Held.held.head(ls)), before, ls, left)}
      == Step.Asked{D.with(Held.held.head(ls), body),
        Next.next.of(_, before, ls, after)} : Step.Heard}
  Equal.cong(Next.Next, Step.Heard,
    x => Step.Asked{D.with(Held.held.head(ls), body), x},
    Held.held.next(Step.step.bad(Held.held.head(ls)), before, ls, left),
    Next.next.of(Step.step.bad(Held.held.head(ls)), before, ls, after),
    next_same(Step.step.bad(Held.held.head(ls)), before, ls, after, left, n, e,
      skip_body(body, left)))

# what is held of it is heard as that request, a bad one too
law heard_whole:
  for req: Http.Request
  for -body: Bytes.Bytes
  for +old: Bool
  for +before: String
  for +ls: List<&2, String>
  for +left: String
  {D.heard(Held.held.whole.of(req, body, old, before, ls, left))
    == Step.Asked{D.with(req, Bytes.to_string(body)),
      Held.held.next(Step.step.bad(req), before, ls, left)} : Step.Heard}

def heard_whole(req, body, old, before, ls, left):
  match req:
    case Http.Bad{_}:
      {==}
    case Http.Request{_, _, _, _}:
      {==}

def Laws.held_request(before, _at, size, body, left, e, e_size):
  +ls = String.lines(before)
  +req = Held.held.head(ls)
  Equal.trans(Step.Heard,
    D.heard(Held.held.whole.of(req, body, Step.step.old(ls), before, ls,
      left)),
    Step.Asked{D.with(req, Bytes.to_string(body)),
      Held.held.next(Step.step.bad(req), before, ls, left)},
    Step.step.asked.cut(Http.Cut{before, Bytes.to_string(body) ++ left}),
    heard_whole(req, body, Step.step.old(ls), before, ls, left),
    whole_same(before, ls, Bytes.to_string(body), left,
      Equal.trans(Held.Ahead,
        Held.Measured{String.length(Bytes.to_string(body))},
        Held.Measured{size}, Held.held.ahead(before, ls),
        Equal.cong(Nat, Held.Ahead, x => Held.Measured{x},
          String.length(Bytes.to_string(body)), size, e_size), e)))

# --- when to stop ---

law ge_add:
  for a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.is_ge(Nat.add(a, b), Nat.add(a, c)) == Nat.is_ge(b, c) : Bool}

def ge_add(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+a:
      ge_add(a, b, c)

law count_same:
  for f: Http.Frame
  for +after: String
  for +n: Nat
  for +e: {Held.Measured{n} == Held.held.framed(f) : Held.Ahead}
  {Nat.is_ge(Http.octs.len(after), n)
    == Step.step.settled(Http.hear.body(f, after)) : Bool}

def count_same(f, after, n, e):
  match f:
    case Http.Sized{+k}:
      %octets_size(n, k, Nat.is_lt(k, 2147483648n), e) :
        {Nat.is_ge(Http.octs.len(after), n)
          == Nat.is_ge(Http.octs.len(after), _) : Bool}
      {==}
    case Http.Bare{}:
      not_measured({Nat.is_ge(Http.octs.len(after), n) == True{} : Bool}, n,
        Held.Alone{}, e, {==})
    case Http.Chunked{}:
      not_measured({Nat.is_ge(Http.octs.len(after), n)
        == Step.step.settled(Http.hear.body(Http.Chunked{}, after)) : Bool}, n,
        Held.Followed{}, e, {==})
    case Http.Closed{}:
      not_measured({Nat.is_ge(Http.octs.len(after), n) == False{} : Bool}, n,
        Held.Followed{}, e, {==})

def Laws.held_there(_raw, before, after, at, size, e):
  Equal.trans(Bool, Nat.is_ge(Nat.add(U32.to_nat(at), Http.octs.len(after)),
      Nat.add(U32.to_nat(at), size)), Nat.is_ge(Http.octs.len(after), size),
    Step.step.settled(Http.hear.body(Step.step.frame.lined(before,
      String.lines(before)), after)),
    ge_add(U32.to_nat(at), Http.octs.len(after), size),
    count_same(Step.step.frame.lined(before, String.lines(before)), after, size,
      e))

law not_alone:
  for -P: Data
  for -a: Held.Ahead
  for e: {Held.Alone{} == a : Held.Ahead}
  for h: {alone(a) == False{} : Bool}
  P

def not_alone(P, a, e, h):
  M1.eq.bit.absurd(&2, P, Equal.sym(Bool, True{}, False{}, Equal.trans(Bool,
    True{}, alone(a), False{},
    Equal.cong(Held.Ahead, Bool, x => alone(x), Held.Alone{}, a, e), h)))

law octets_not:
  for n: Nat
  for fits: Bool
  {alone(Held.held.octets(n, fits)) == False{} : Bool}

def octets_not(_n, fits):
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

law alone_done:
  for f: Http.Frame
  for +after: String
  for +e: {Held.Alone{} == Held.held.framed(f) : Held.Ahead}
  {Step.step.settled(Http.hear.body(f, after)) == True{} : Bool}

def alone_done(f, after, e):
  match f:
    case Http.Bare{}:
      {==}
    case Http.Sized{+k}:
      not_alone({Step.step.settled(Http.hear.body(Http.Sized{k}, after))
        == True{} : Bool}, Held.held.octets(k, Nat.is_lt(k, 2147483648n)), e,
        octets_not(k, Nat.is_lt(k, 2147483648n)))
    case Http.Chunked{}:
      not_alone({Step.step.settled(Http.hear.body(Http.Chunked{}, after))
        == True{} : Bool}, Held.Followed{}, e, {==})
    case Http.Closed{}:
      not_alone({False{} == True{} : Bool}, Held.Followed{}, e, {==})

def Laws.held_alone(_raw, before, after, e):
  alone_done(Step.step.frame.lined(before, String.lines(before)), after, e)

def Laws.held_apart(req):
  match req:
    case Http.Bad{_why}:
      {==}
    case Http.Request{_method, _target, _headers, _body}:
      {==}
