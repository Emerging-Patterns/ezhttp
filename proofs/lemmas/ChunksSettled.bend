# a chunked body whose walk is over (step.over) reads the same with more text
# after it
import Base
import ../../src/http.bend as Http
import ../../src/step.bend as Step
import ../ResponseCompleteByFraming.bend as PWhole
import ./BaseEqualities.bend as M1
import ./NatOrder.bend as M3
import ./WalksOverAppendedText.bend as W

# --- the scan and the decode of a chunked body as one reading ---

# a chunked body read: why it is refused, or its chunks joined
type Read is Data:
  No{why: String}
  Yes{body: String}

# a chunk put in front of what the rest read
def join(s: String, r: Read) -> Read:
  match r:
    case No{why}:
      No{why}
    case Yes{t}:
      Yes{s ++ t}

# a chunk of n octets, once it is known whether it is whole
def data(
  ready: Bool,
  +n: Nat,
  +after: String,
  rest: Http.Cut -> Read
) -> Read:
  match ready:
    case False{}:
      No{Http.chunk.short()}
    case True{}:
      join(Http.octs.take(after, n),
        rest(Http.divide(Http.octs.drop(after, Nat.add(n, 2n)), "\r\n")))

# a chunk of size n: the last one when n is 0
def size(
  zero: Bool,
  +n: Nat,
  +after: String,
  rest: Http.Cut -> Read
) -> Read:
  match zero:
    case True{}:
      Yes{""}
    case False{}:
      data(Http.chunks.ready(after, n), n, after, rest)

# a chunk-size line, once it is known whether it is a size
def line(
  ok: Bool,
  +before: String,
  +after: String,
  rest: Http.Cut -> Read
) -> Read:
  match ok:
    case False{}:
      No{Http.chunk.bad()}
    case True{}:
      +n = Http.hexlen(before)
      size(Nat.is_eq(n, 0n), n, after, rest)

# the chunks in turn
def read(fuel: Nat, c: Http.Cut) -> Read:
  match fuel c:
    case 0n _:
      No{"the chunked body is truncated"}
    case 1n+f Http.NoCut{}:
      No{Http.chunk.short()}
    case 1n+f Http.Cut{+before, +after}:
      line(Http.hex.well(Http.chunks.token(before)), before, after,
        cut => read(f, cut))

# what the scan and the decode say together
def both(m: Maybe<&2, String>, s: String) -> Read:
  match m:
    case None{}:
      Yes{s}
    case Some{why}:
      No{why}

law both_join:
  for m: Maybe<&2, String>
  for s: String
  for t: String
  {both(m, s ++ t) == join(s, both(m, t)) : Read}

def both_join(m, _s, _t):
  match m:
    case None{}:
      {==}
    case Some{why}:
      {==}

law read_is.data:
  for ready: Bool
  for +n: Nat
  for +after: String
  for +f: Nat
  for ih: @c: Http.Cut -> {both(Http.chunks.scan(f, c), Http.chunks(f, c))
    == read(f, c) : Read}
  {both(Http.chunks.scan.step(Http.chunks.next.of(False{}, ready, after, n),
    cut => Http.chunks.scan(f, cut)),
    Http.octs.take(after, n) ++ Http.chunks(f,
      Http.divide(Http.octs.drop(after, Nat.add(n, 2n)), "\r\n")))
    == data(ready, n, after, cut => read(f, cut)) : Read}

def read_is.data(ready, n, after, f, ih):
  match ready:
    case False{}:
      {==}
    case True{}:
      +c = Http.divide(Http.octs.drop(after, Nat.add(n, 2n)), "\r\n")
      +s = Http.octs.take(after, n)
      Equal.trans(Read, both(Http.chunks.scan(f, c), s ++ Http.chunks(f, c)),
        join(s, both(Http.chunks.scan(f, c), Http.chunks(f, c))),
        join(s, read(f, c)),
        both_join(Http.chunks.scan(f, c), s, Http.chunks(f, c)),
        Equal.cong(Read, Read, r => join(s, r),
          both(Http.chunks.scan(f, c), Http.chunks(f, c)), read(f, c), ih(c)))

law read_is.size:
  for zero: Bool
  for +n: Nat
  for +after: String
  for +f: Nat
  for ih: @c: Http.Cut -> {both(Http.chunks.scan(f, c), Http.chunks(f, c))
    == read(f, c) : Read}
  {both(Http.chunks.scan.step(Http.chunks.next.of(zero,
    Http.chunks.ready(after, n), after, n), cut => Http.chunks.scan(f, cut)),
    Http.chunks.more(n, after, _u => Http.chunks(f,
      Http.divide(Http.octs.drop(after, Nat.add(n, 2n)), "\r\n")), zero))
    == size(zero, n, after, cut => read(f, cut)) : Read}

def read_is.size(zero, n, after, f, ih):
  match zero:
    case True{}:
      {==}
    case False{}:
      read_is.data(Http.chunks.ready(after, n), n, after, f, ih)

law read_is.line:
  for ok: Bool
  for +before: String
  for +after: String
  for +f: Nat
  for ih: @c: Http.Cut -> {both(Http.chunks.scan(f, c), Http.chunks(f, c))
    == read(f, c) : Read}
  {both(Http.chunks.scan.step(Http.chunks.next.hex(before, after, ok),
    cut => Http.chunks.scan(f, cut)), Http.chunks(1n+f,
      Http.Cut{before, after}))
    == line(ok, before, after, cut => read(f, cut)) : Read}

def read_is.line(ok, before, after, f, ih):
  match ok:
    case False{}:
      {==}
    case True{}:
      +n = Http.hexlen(before)
      read_is.size(Nat.is_eq(n, 0n), n, after, f, ih)

# the scan and the decode are that one reading
law read_is:
  for fuel: Nat
  for c: Http.Cut
  {both(Http.chunks.scan(fuel, c), Http.chunks(fuel, c)) == read(fuel, c)
    : Read}

def read_is(fuel, c):
  match fuel c:
    case 0n _:
      {==}
    case 1n+f Http.NoCut{}:
      {==}
    case 1n+g Http.Cut{+before, +after}:
      +f = g
      read_is.line(Http.hex.well(Http.chunks.token(before)), before, after, f,
        cut => read_is(f, cut))

# --- octets taken from a text that has them ---

law take_zero:
  for b: String
  {Http.octs.take(b, 0n) == "" : String}

def take_zero(b):
  match b:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

law take_app.arm:
  for +h: Char
  for +t: String
  for +b: String
  for +k: Nat
  for c: Bool
  for ih: {Http.octs.take(t ++ b, k) == Http.octs.take(t, k) : String}
  {Http.octs.take.step(c, h, _u => Http.octs.take(t ++ b, k))
    == Http.octs.take.step(c, h, _u => Http.octs.take(t, k)) : String}

def take_app.arm(h, t, b, k, c, ih):
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.cong(String, String, x => SCon{h, x}, Http.octs.take(t ++ b, k),
        Http.octs.take(t, k), ih)

law take_app:
  for s: String
  for +b: String
  for n: Nat
  for e: {False{} == Nat.is_lt(Http.octs.len(s), n) : Bool}
  {Http.octs.take(s ++ b, n) == Http.octs.take(s, n) : String}

def take_app(s, b, n, e):
  match s n:
    case SNil{} 0n:
      take_zero(b)
    case SNil{} 1n+m:
      M1.eq.bit.absurd(&2, {Http.octs.take(b, 1n+m) == "" : String}, e)
    case SCon{h, t} 0n:
      {==}
    case SCon{+h, +t} 1n+q:
      +m = q
      take_app.arm(h, t, b, Nat.sub(m, 0n), Nat.is_lt(1n+m, 1n),
        take_app(t, b, Nat.sub(m, 0n),
          Equal.trans(Bool, False{}, Nat.is_lt(Http.octs.len(t), m),
            Nat.is_lt(Http.octs.len(t), Nat.sub(m, 0n)), e,
            Equal.cong(Nat, Bool, x => Nat.is_lt(Http.octs.len(t), x), m,
              Nat.sub(m, 0n),
              Equal.sym(Nat, Nat.sub(m, 0n), m, M3.sub_zero(m))))))

law lt_less:
  for a: Nat
  for n: Nat
  for +j: Nat
  for e: {Nat.is_lt(a, Nat.add(n, j)) == False{} : Bool}
  {False{} == Nat.is_lt(a, n) : Bool}

def lt_less(a, n, j, e):
  match a n:
    case 0n 0n:
      {==}
    case 1n+p 0n:
      {==}
    case 0n 1n+q:
      M1.eq.bit.absurd(&2, {False{} == Nat.is_lt(0n, 1n+q) : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case 1n+p 1n+q:
      lt_less(p, q, j, e)

# a text that has n octets and j more is not shorter than n
law has_long:
  for +s: String
  for +n: Nat
  for +j: Nat
  for e: {Http.octs.has(s, Nat.add(n, j)) == True{} : Bool}
  {False{} == Nat.is_lt(Http.octs.len(s), n) : Bool}

def has_long(s, n, j, e):
  +lt = Nat.is_lt(Http.octs.len(s), Nat.add(n, j))
  lt_less(Http.octs.len(s), n, j,
    M1.eq.not.true(lt, Equal.trans(Bool, Bool.not(lt),
      Http.octs.has(s, Nat.add(n, j)), True{},
      Equal.sym(Bool, Http.octs.has(s, Nat.add(n, j)), Bool.not(lt),
        PWhole.has_len(s, Nat.add(n, j))), e)))

# --- one chunk, with more text after it ---

# whether what a skip left holds the octets still to skip and then a CRLF
def crlf_after(+l: Nat, +r: String) -> Bool:
  Bool.and(Http.octs.has(r, Nat.add(l, 2n)), String.starts_with(r, "\r\n"))

law ready_skip:
  for +after: String
  for +n: Nat
  for +l: Nat
  for +r: String
  for +esk: {Http.Over{l, r} == Http.octs.skip(after, n) : Http.Skip}
  {Http.chunks.ready(after, n) == crlf_after(l, r) : Bool}

def ready_skip(after, n, l, r, esk):
  +sk = Http.octs.skip(after, n)
  +back = Equal.sym(Http.Skip, Http.Over{l, r}, sk, esk)
  +eh = Equal.trans(Bool, Http.octs.has(after, Nat.add(n, 2n)), W.sk.has(sk, 2n),
    Http.octs.has(r, Nat.add(l, 2n)), W.skip_has(after, n, 2n),
    Equal.cong(Http.Skip, Bool, x => W.sk.has(x, 2n), sk, Http.Over{l, r}, back))
  +et = Equal.trans(String, Http.octs.drop(after, n), W.sk.text(sk), r,
    W.skip_text(after, n),
    Equal.cong(Http.Skip, String, x => W.sk.text(x), sk, Http.Over{l, r}, back))
  Equal.trans(Bool, Http.chunks.ready(after, n),
    Bool.and(Http.octs.has(r, Nat.add(l, 2n)),
      String.starts_with(Http.octs.drop(after, n), "\r\n")),
    crlf_after(l, r),
    Equal.cong(Bool, Bool, x => Bool.and(x,
      String.starts_with(Http.octs.drop(after, n), "\r\n")),
      Http.octs.has(after, Nat.add(n, 2n)), Http.octs.has(r, Nat.add(l, 2n)),
      eh),
    Equal.cong(String, Bool, x => Bool.and(Http.octs.has(r, Nat.add(l, 2n)),
      String.starts_with(x, "\r\n")), Http.octs.drop(after, n), r, et))

law skip_more:
  for +after: String
  for +b: String
  for +n: Nat
  for +l: Nat
  for +r: String
  for esk: {Http.Over{l, r} == Http.octs.skip(after, n) : Http.Skip}
  {Http.Over{l, r ++ b} == Http.octs.skip(after ++ b, n) : Http.Skip}

def skip_more(after, b, n, l, r, esk):
  Equal.trans(Http.Skip, Http.Over{l, r ++ b},
    W.sk.then(Http.octs.skip(after, n), b), Http.octs.skip(after ++ b, n),
    Equal.cong(Http.Skip, Http.Skip, x => W.sk.then(x, b), Http.Over{l, r},
      Http.octs.skip(after, n), esk),
    Equal.sym(Http.Skip, Http.octs.skip(after ++ b, n),
      W.sk.then(Http.octs.skip(after, n), b), W.skip_app(after, b, n)))

law crlf_more:
  for +b: String
  for +l: Nat
  for +r: String
  for +e: {crlf_after(l, r) == True{} : Bool}
  {crlf_after(l, r ++ b) == True{} : Bool}

def crlf_more(b, l, r, e):
  +has = Http.octs.has(r, Nat.add(l, 2n))
  +sw = String.starts_with(r, "\r\n")
  Equal.trans(Bool, crlf_after(l, r ++ b),
    Bool.and(True{}, String.starts_with(r ++ b, "\r\n")), True{},
    Equal.cong(Bool, Bool,
      x => Bool.and(x, String.starts_with(r ++ b, "\r\n")),
      Http.octs.has(r ++ b, Nat.add(l, 2n)), True{},
      W.has_app(r, b, Nat.add(l, 2n),
        Equal.sym(Bool, has, True{}, M1.eq.and.left(has, sw, e)))),
    W.sw_app(r, "\r\n", b,
      Equal.sym(Bool, sw, True{}, M1.eq.and.right(has, sw, e))))

law whole_chunk:
  for +g: Nat
  for +k: Nat
  for +after: String
  for +b: String
  for +n: Nat
  for +l: Nat
  for +r: String
  for +esk: {Http.Over{l, r} == Http.octs.skip(after, n) : Http.Skip}
  for +erd: {crlf_after(l, r) == True{} : Bool}
  for e: {True{} == Step.step.over(Http.walk(g, Http.octs.drop(r,
    Nat.add(l, 2n)))) : Bool}
  for ih: @s: String -> @e: {True{} == Step.step.over(Http.walk(g, s)) : Bool}
    -> {read(Nat.add(g, k), Http.divide(s ++ b, "\r\n"))
      == read(g, Http.divide(s, "\r\n")) : Read}
  {data(Http.chunks.ready(after ++ b, n), n, after ++ b,
    cut => read(Nat.add(g, k), cut))
    == data(Http.chunks.ready(after, n), n, after, cut => read(g, cut)) : Read}

def whole_chunk(g, k, after, b, n, l, r, esk, erd, e, ih):
  +n2 = Nat.add(n, 2n)
  +rest = Http.octs.drop(after, n2)
  +sk = Http.octs.skip(after, n)
  +has = Equal.trans(Bool, Http.octs.has(after, n2), W.sk.has(sk, 2n), True{},
    W.skip_has(after, n, 2n),
    Equal.trans(Bool, W.sk.has(sk, 2n), Http.octs.has(r, Nat.add(l, 2n)),
      True{}, Equal.cong(Http.Skip, Bool, x => W.sk.has(x, 2n), sk,
        Http.Over{l, r}, Equal.sym(Http.Skip, Http.Over{l, r}, sk, esk)),
      M1.eq.and.left(Http.octs.has(r, Nat.add(l, 2n)),
        String.starts_with(r, "\r\n"), erd)))
  +ed = Equal.trans(String, Http.octs.drop(r, Nat.add(l, 2n)),
    W.sk.drop(sk, 2n), rest,
    Equal.cong(Http.Skip, String, x => W.sk.drop(x, 2n), Http.Over{l, r}, sk,
      esk),
    Equal.sym(String, rest, W.sk.drop(sk, 2n), W.skip_drop(after, n, 2n)))
  +e2 = Equal.trans(Bool, True{},
    Step.step.over(Http.walk(g, Http.octs.drop(r, Nat.add(l, 2n)))),
    Step.step.over(Http.walk(g, rest)), e,
    Equal.cong(String, Bool, x => Step.step.over(Http.walk(g, x)),
      Http.octs.drop(r, Nat.add(l, 2n)), rest, ed))
  +one = Equal.trans(Bool, Http.chunks.ready(after, n), crlf_after(l, r),
    True{}, ready_skip(after, n, l, r, esk), erd)
  +two = Equal.trans(Bool, Http.chunks.ready(after ++ b, n),
    crlf_after(l, r ++ b), True{},
    ready_skip(after ++ b, n, l, r ++ b, skip_more(after, b, n, l, r, esk)),
    crlf_more(b, l, r, erd))
  %Equal.sym(Bool, Http.chunks.ready(after, n), True{}, one)
    : {data(Http.chunks.ready(after ++ b, n), n, after ++ b,
      cut => read(Nat.add(g, k), cut))
      == data(_, n, after, cut => read(g, cut)) : Read}
  %Equal.sym(Bool, Http.chunks.ready(after ++ b, n), True{}, two)
    : {data(_, n, after ++ b, cut => read(Nat.add(g, k), cut))
      == data(True{}, n, after, cut => read(g, cut)) : Read}
  %Equal.sym(String, Http.octs.take(after ++ b, n), Http.octs.take(after, n),
    take_app(after, b, n, has_long(after, n, 2n, has)))
    : {join(_, read(Nat.add(g, k),
      Http.divide(Http.octs.drop(after ++ b, n2), "\r\n")))
      == data(True{}, n, after, cut => read(g, cut)) : Read}
  %Equal.sym(String, Http.octs.drop(after ++ b, n2), rest ++ b,
    W.drop_app(after, b, n2, Equal.sym(Bool, Http.octs.has(after, n2), True{},
      has)))
    : {join(Http.octs.take(after, n), read(Nat.add(g, k),
      Http.divide(_, "\r\n")))
      == data(True{}, n, after, cut => read(g, cut)) : Read}
  Equal.cong(Read, Read, x => join(Http.octs.take(after, n), x),
    read(Nat.add(g, k), Http.divide(rest ++ b, "\r\n")),
    read(g, Http.divide(rest, "\r\n")), ih(rest)(e2))

# a text cut at a pattern is cut there with more text after it
law cut_more:
  for +raw: String
  for +pat: String
  for +b: String
  for +before: String
  for +after: String
  for +ec: {Http.Cut{before, after} == Http.divide(raw, pat) : Http.Cut}
  {Http.divide(raw ++ b, pat) == Http.Cut{before, after ++ b} : Http.Cut}

def cut_more(raw, pat, b, before, after, ec):
  Equal.trans(Http.Cut, Http.divide(raw ++ b, pat),
    W.cut.app(Http.divide(raw, pat), b), Http.Cut{before, after ++ b},
    W.divide_app(raw, pat, b,
      Equal.cong(Http.Cut, Bool, x => W.cut.is(x), Http.Cut{before, after},
        Http.divide(raw, pat), ec)),
    Equal.cong(Http.Cut, Http.Cut, x => W.cut.app(x, b),
      Http.divide(raw, pat), Http.Cut{before, after},
      Equal.sym(Http.Cut, Http.Cut{before, after}, Http.divide(raw, pat), ec)))

law and_false:
  for a: Bool
  {Bool.and(a, False{}) == False{} : Bool}

def and_false(a):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

# text that is not a CRLF is still none with more after it
law torn_more:
  for r: String
  for +b: String
  for +e: {True{} == Step.step.torn.at(r) : Bool}
  {String.starts_with(r ++ b, "\r\n") == False{} : Bool}

def torn_more(r, b, e):
  match r:
    case SNil{}:
      M1.eq.bit.absurd(&2, {String.starts_with(b, "\r\n") == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case SCon{+a, t}:
      match t:
        case SNil{}:
          M1.eq.bit.absurd(&2, {String.starts_with(SCon{a, b}, "\r\n")
            == False{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
        case SCon{+c, +u}:
          +s: String = SCon{a, SCon{c, u}}
          Equal.trans(Bool, String.starts_with(s ++ b, "\r\n"),
            String.starts_with(s, "\r\n"), False{},
            W.sw_long(s, "\r\n", b,
              Equal.sym(Bool, Nat.is_lt(String.length(u), 0n), False{},
                M3.lt_zero(String.length(u)))),
            M1.eq.not.true(String.starts_with(s, "\r\n"),
              Equal.sym(Bool, True{}, Bool.not(String.starts_with(s, "\r\n")),
                e)))

law torn_now:
  for r: String
  for +e: {True{} == Step.step.torn.at(r) : Bool}
  {String.starts_with(r, "\r\n") == False{} : Bool}

def torn_now(r, e):
  match r:
    case SNil{}:
      {==}
    case SCon{+a, t}:
      match t:
        case SNil{}:
          M1.eq.bit.absurd(&2, {String.starts_with(SCon{a, ""}, "\r\n")
            == False{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
        case SCon{+c, +u}:
          +s: String = SCon{a, SCon{c, u}}
          M1.eq.not.true(String.starts_with(s, "\r\n"),
            Equal.sym(Bool, True{}, Bool.not(String.starts_with(s, "\r\n")), e))

# text that is not a CRLF ends no chunk
law crlf_none:
  for +l: Nat
  for +r: String
  for e: {String.starts_with(r, "\r\n") == False{} : Bool}
  {crlf_after(l, r) == False{} : Bool}

def crlf_none(l, r, e):
  +has = Http.octs.has(r, Nat.add(l, 2n))
  Equal.trans(Bool, crlf_after(l, r), Bool.and(has, False{}), False{},
    Equal.cong(Bool, Bool, x => Bool.and(has, x),
      String.starts_with(r, "\r\n"), False{}, e), and_false(has))

law torn_chunk:
  for +g: Nat
  for +k: Nat
  for +after: String
  for +b: String
  for +n: Nat
  for +l: Nat
  for +r: String
  for +esk: {Http.Over{l, r} == Http.octs.skip(after, n) : Http.Skip}
  for +e: {True{} == Step.step.torn.at(r) : Bool}
  {data(Http.chunks.ready(after ++ b, n), n, after ++ b,
    cut => read(Nat.add(g, k), cut))
    == data(Http.chunks.ready(after, n), n, after, cut => read(g, cut)) : Read}

def torn_chunk(g, k, after, b, n, l, r, esk, e):
  +one = Equal.trans(Bool, Http.chunks.ready(after, n), crlf_after(l, r),
    False{}, ready_skip(after, n, l, r, esk),
    crlf_none(l, r, torn_now(r, e)))
  +two = Equal.trans(Bool, Http.chunks.ready(after ++ b, n),
    crlf_after(l, r ++ b), False{},
    ready_skip(after ++ b, n, l, r ++ b, skip_more(after, b, n, l, r, esk)),
    crlf_none(l, r ++ b, torn_more(r, b, e)))
  %Equal.sym(Bool, Http.chunks.ready(after, n), False{}, one)
    : {data(Http.chunks.ready(after ++ b, n), n, after ++ b,
      cut => read(Nat.add(g, k), cut))
      == data(_, n, after, cut => read(g, cut)) : Read}
  %Equal.sym(Bool, Http.chunks.ready(after ++ b, n), False{}, two)
    : {data(_, n, after ++ b, cut => read(Nat.add(g, k), cut))
      == data(False{}, n, after, cut => read(g, cut)) : Read}
  {==}

law settled.crlf:
  for +g: Nat
  for +k: Nat
  for +after: String
  for +b: String
  for +n: Nat
  for +l: Nat
  for +r: String
  for rd: Bool
  for +esk: {Http.Over{l, r} == Http.octs.skip(after, n) : Http.Skip}
  for erd: {rd == crlf_after(l, r) : Bool}
  for +e: {True{} == Step.step.over(Http.walk.crlf(g, l, r, rd,
    s => Http.walk(g, s))) : Bool}
  for ih: @s: String -> @e: {True{} == Step.step.over(Http.walk(g, s)) : Bool}
    -> {read(Nat.add(g, k), Http.divide(s ++ b, "\r\n"))
      == read(g, Http.divide(s, "\r\n")) : Read}
  {data(Http.chunks.ready(after ++ b, n), n, after ++ b,
    cut => read(Nat.add(g, k), cut))
    == data(Http.chunks.ready(after, n), n, after, cut => read(g, cut)) : Read}

def settled.crlf(g, k, after, b, n, l, r, rd, esk, erd, e, ih):
  match rd:
    case True{}:
      whole_chunk(g, k, after, b, n, l, r, esk,
        Equal.sym(Bool, True{}, crlf_after(l, r), erd), e, ih)
    case False{}:
      torn_chunk(g, k, after, b, n, l, r, esk, e)

law settled.data:
  for +g: Nat
  for +k: Nat
  for +after: String
  for +b: String
  for +n: Nat
  for sk: Http.Skip
  for +esk: {sk == Http.octs.skip(after, n) : Http.Skip}
  for +e: {True{} == Step.step.over(Http.walk.data(g, sk,
    s => Http.walk(g, s))) : Bool}
  for ih: @s: String -> @e: {True{} == Step.step.over(Http.walk(g, s)) : Bool}
    -> {read(Nat.add(g, k), Http.divide(s ++ b, "\r\n"))
      == read(g, Http.divide(s, "\r\n")) : Read}
  {data(Http.chunks.ready(after ++ b, n), n, after ++ b,
    cut => read(Nat.add(g, k), cut))
    == data(Http.chunks.ready(after, n), n, after, cut => read(g, cut)) : Read}

def settled.data(g, k, after, b, n, sk, esk, e, ih):
  match sk:
    case Http.Short{o}:
      M1.eq.bit.absurd(&2, {data(Http.chunks.ready(after ++ b, n), n,
        after ++ b, cut => read(Nat.add(g, k), cut))
        == data(Http.chunks.ready(after, n), n, after, cut => read(g, cut))
        : Read}, Equal.sym(Bool, True{}, False{}, e))
    case Http.Over{+l, +r}:
      settled.crlf(g, k, after, b, n, l, r, crlf_after(l, r), esk, {==}, e, ih)

law settled.size:
  for +g: Nat
  for +k: Nat
  for +rest: String
  for +after: String
  for +b: String
  for +n: Nat
  for zero: Bool
  for +e: {True{} == Step.step.over(Http.walk.size(g, rest, after, n, zero,
    s => Http.walk(g, s))) : Bool}
  for ih: @s: String -> @e: {True{} == Step.step.over(Http.walk(g, s)) : Bool}
    -> {read(Nat.add(g, k), Http.divide(s ++ b, "\r\n"))
      == read(g, Http.divide(s, "\r\n")) : Read}
  {size(zero, n, after ++ b, cut => read(Nat.add(g, k), cut))
    == size(zero, n, after, cut => read(g, cut)) : Read}

def settled.size(g, k, rest, after, b, n, zero, e, ih):
  match zero:
    case True{}:
      {==}
    case False{}:
      settled.data(g, k, after, b, n, Http.octs.skip(after, n), {==}, e, ih)

law settled.line:
  for +g: Nat
  for +k: Nat
  for +rest: String
  for +before: String
  for +after: String
  for +b: String
  for ok: Bool
  for +e: {True{} == Step.step.over(Http.walk.hex(g, rest, before, after, ok,
    s => Http.walk(g, s))) : Bool}
  for ih: @s: String -> @e: {True{} == Step.step.over(Http.walk(g, s)) : Bool}
    -> {read(Nat.add(g, k), Http.divide(s ++ b, "\r\n"))
      == read(g, Http.divide(s, "\r\n")) : Read}
  {line(ok, before, after ++ b, cut => read(Nat.add(g, k), cut))
    == line(ok, before, after, cut => read(g, cut)) : Read}

def settled.line(g, k, rest, before, after, b, ok, e, ih):
  match ok:
    case False{}:
      {==}
    case True{}:
      +n = Http.hexlen(before)
      settled.size(g, k, rest, after, b, n, Nat.is_eq(n, 0n), e, ih)

law settled.at:
  for +g: Nat
  for +k: Nat
  for +rest: String
  for +b: String
  for c: Http.Cut
  for +ec: {c == Http.divide(rest, "\r\n") : Http.Cut}
  for +e: {True{} == Step.step.over(Http.walk.at(g, rest, c,
    s => Http.walk(g, s))) : Bool}
  for ih: @s: String -> @e: {True{} == Step.step.over(Http.walk(g, s)) : Bool}
    -> {read(Nat.add(g, k), Http.divide(s ++ b, "\r\n"))
      == read(g, Http.divide(s, "\r\n")) : Read}
  {read(1n+Nat.add(g, k), Http.divide(rest ++ b, "\r\n"))
    == read(1n+g, c) : Read}

def settled.at(g, k, rest, b, c, ec, e, ih):
  match c:
    case Http.NoCut{}:
      M1.eq.bit.absurd(&2, {read(1n+Nat.add(g, k),
        Http.divide(rest ++ b, "\r\n")) == read(1n+g, Http.NoCut{}) : Read},
        Equal.sym(Bool, True{}, False{}, e))
    case Http.Cut{+before, +after}:
      Equal.trans(Read, read(1n+Nat.add(g, k), Http.divide(rest ++ b, "\r\n")),
        read(1n+Nat.add(g, k), Http.Cut{before, after ++ b}),
        read(1n+g, Http.Cut{before, after}),
        Equal.cong(Http.Cut, Read, x => read(1n+Nat.add(g, k), x),
          Http.divide(rest ++ b, "\r\n"), Http.Cut{before, after ++ b},
          cut_more(rest, "\r\n", b, before, after, ec)),
        settled.line(g, k, rest, before, after, b,
          Http.hex.well(Http.chunks.token(before)), e, ih))

# a chunked body whose walk is over reads the same with more text after it
law settled:
  for f: Nat
  for +k: Nat
  for +rest: String
  for +b: String
  for +e: {True{} == Step.step.over(Http.walk(f, rest)) : Bool}
  {read(Nat.add(f, k), Http.divide(rest ++ b, "\r\n"))
    == read(f, Http.divide(rest, "\r\n")) : Read}

def settled(f, k, rest, b, e):
  match f:
    case 0n:
      M1.eq.bit.absurd(&2, {read(k, Http.divide(rest ++ b, "\r\n"))
        == read(0n, Http.divide(rest, "\r\n")) : Read},
        Equal.sym(Bool, True{}, False{}, e))
    case 1n+f2:
      +g = f2
      settled.at(g, k, rest, b, Http.divide(rest, "\r\n"), {==}, e,
        s => e2 => settled(g, k, s, b, e2))
