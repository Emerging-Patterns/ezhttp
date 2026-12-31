# proofs of laws/HeadReadInOnePass.bend. What the pass says of the head's lines
# is proofs/lemmas/HeadScan.bend's; here that is made into what the server's
# readings of those lines ask
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/http.bend as Http
import ../src/safe.bend as Safe
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../src/held.bend as Held
import ../src/expect.bend as Expect
import ../src/headscan.bend as Head
import ../laws/HeadReadInOnePass.bend as Laws
import ../laws/HeadWalkedAsSpecified.bend as Walked
import ./HeadWalkedAsSpecified.bend as _Walked
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/HeadScan.bend as Scan

# --- the halves of a pair ---

# the first of a pair
def pair.one(-A: Type, -B: Type, r: A & B) -> A:
  (a, _b) = r
  a

# and the second
def pair.two(-A: Type, -B: Type, r: A & B) -> B:
  (_a, b) = r
  b

# --- a field looked up by its name ---

# a name in lower case with no colon
def colonless(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{c, t}:
      Bool.and(Bool.not(Char.is_eq(':', c)), colonless(t))

# a line opens with a name and its colon exactly when the name it has is that
# one
law opens:
  for n: String
  for name: String
  for +rw: String
  for c: {colonless(n) == True{} : Bool}
  for t: {Scan.toks(name) == True{} : Bool}
  {Http.head.opens(n ++ ":", name ++ SCon{':', rw}) == Head.named(n, name)
    : Bool}

def opens(n, name, rw, c, t):
  match n name:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{Chr{+x}, +s}:
      +low = Scan.holds.low(Safe.tchar.quick(x), x,
        M1.eq.and.left(Head.name.holds(x), Scan.toks(s), t))
      %Equal.sym(Bool, Char.is_eq(Char.to_lower(Chr{x}), ':'), False{}, low)
        : {Safe.all.step(_, _u => True{}) == False{} : Bool}
      {==}
    case SCon{+p, +ps} SNil{}:
      +no = Scan.not_true(Char.is_eq(':', p),
        M1.eq.and.left(Bool.not(Char.is_eq(':', p)), colonless(ps), c))
      %Equal.sym(Bool, Char.is_eq(':', p), False{}, no) :
        {Safe.all.step(_, _u => Http.head.opens(ps ++ ":", rw)) == False{}
          : Bool}
      {==}
    case SCon{+p, +ps} SCon{Chr{+x}, +s}:
      +ih = opens(ps, s, rw,
        M1.eq.and.right(Bool.not(Char.is_eq(':', p)), colonless(ps), c),
        M1.eq.and.right(Head.name.holds(x), Scan.toks(s), t))
      %ih : {Safe.all.step(Char.is_eq(Char.to_lower(Chr{x}), p),
          _u => Http.head.opens(ps ++ ":", s ++ SCon{':', rw}))
        == Safe.all.step(Char.is_eq(Char.to_lower(Chr{x}), p), _v => _) : Bool}
      {==}

law second:
  for a: Bool
  for +b: Bool
  for e: {Safe.all.step(a, _u => b) == True{} : Bool}
  {b == True{} : Bool}

def second(a, b, e):
  match a:
    case True{}:
      e
    case False{}:
      M1.eq.bit.absurd(&2, {b == True{} : Bool}, e)

law drop_none:
  for s: String
  {String.drop(s, 0n) == s : String}

def drop_none(s):
  match s:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

# and what follows the name and its colon is what follows that many characters
law drops:
  for n: String
  for name: String
  for +rw: String
  for e: {Head.named(n, name) == True{} : Bool}
  {String.drop(name ++ SCon{':', rw}, Nat.add(String.length(n), 1n)) == rw
    : String}

def drops(n, name, rw, e):
  match n name:
    case SNil{} SNil{}:
      drop_none(rw)
    case SNil{} SCon{x, +s}:
      M1.eq.bit.absurd(&2,
        {String.drop(SCon{x, s} ++ SCon{':', rw}, 1n) == rw : String}, e)
    case SCon{p, +ps} SNil{}:
      M1.eq.bit.absurd(&2, {String.drop(SCon{':', rw},
        Nat.add(String.length(SCon{p, ps}), 1n)) == rw : String}, e)
    case SCon{p, +ps} SCon{x, +s}:
      drops(ps, s, rw,
        second(Char.is_eq(Char.to_lower(x), p), Head.named(ps, s), e))

# --- one line ---

# a token's characters and a colon are a field's name, however far in
law walks:
  for t: String
  for +rw: String
  for +e: {Scan.toks(t) == True{} : Bool}
  {Http.name.walk(t ++ SCon{':', rw}, True{}) == True{} : Bool}

def walks(t, rw, e):
  match t:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +s}:
      +tk = Scan.holds.tok(x,
        M1.eq.and.left(Head.name.holds(x), Scan.toks(s), e))
      %Equal.sym(Bool, Safe.tchar.quick(x), True{}, tk) :
        {Http.name.walk.step(_, U32.is_eq(x, 58), True{},
          _u => Http.name.walk(s ++ SCon{':', rw}, True{})) == True{} : Bool}
      walks(s, rw, M1.eq.and.right(Head.name.holds(x), Scan.toks(s), e))

law has_name:
  for name: String
  for +rw: String
  for named: Scan.Named(name)
  {Http.line.named(name ++ SCon{':', rw}) == True{} : Bool}

def has_name(name, rw, named):
  match name:
    case SNil{}:
      (_tk, some) = named
      M1.eq.bit.absurd(&2,
        {Http.line.named(SCon{':', rw}) == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, some))
    case SCon{Chr{+x}, +s}:
      (+tk, _some) = named
      +ok = Scan.holds.tok(x,
        M1.eq.and.left(Head.name.holds(x), Scan.toks(s), tk))
      %Equal.sym(Bool, Safe.tchar.quick(x), True{}, ok) :
        {Http.name.walk.step(_, U32.is_eq(x, 58), False{},
          _u => Http.name.walk(s ++ SCon{':', rw}, True{})) == True{} : Bool}
      walks(s, rw, M1.eq.and.right(Head.name.holds(x), Scan.toks(s), tk))

# the field a line is read as
law field:
  for +name: String
  for +rw: String
  for named: Scan.Named(name)
  for +et: {String.trim(rw) == Http.field.value(rw) : String}
  for +ef: {Http.field.folded(Http.field.value(rw)) == False{} : Bool}
  {Http.head.line(name ++ SCon{':', rw})
    == Some{Http.H{name, Http.field.value(rw)}} : Maybe<&2, Http.Header>}

def field(name, rw, named, et, ef):
  %Equal.sym(Http.Cut, Http.colon.cut(name ++ SCon{':', rw}),
    Http.Cut{name, rw}, Scan.cut_named(name, rw, named)) :
    {Http.head.from_cut(_) == Some{Http.H{name, Http.field.value(rw)}}
      : Maybe<&2, Http.Header>}
  %Equal.sym(String, String.trim(rw), Http.field.value(rw), et) :
    {Http.field.keep(name, _, Http.field.folded(_))
      == Some{Http.H{name, Http.field.value(rw)}} : Maybe<&2, Http.Header>}
  %Equal.sym(Bool, Http.field.folded(Http.field.value(rw)), False{}, ef) :
    {Http.field.keep(name, Http.field.value(rw), _)
      == Some{Http.H{name, Http.field.value(rw)}} : Maybe<&2, Http.Header>}
  {==}

# --- the lines ---

# one more line, looked up by name both ways
law one_value:
  for hit: Bool
  for +n: String
  for +name: String
  for +rw: String
  for +fs: List<&2, Http.Header>
  for +ls: List<&2, String>
  for +eh: {Head.named(n, name) == hit : Bool}
  for +ih: {Head.values(fs, n) == Http.head.values(ls, n) : List<&2, String>}
  {Next.next.value(hit, Http.field.value(rw), Head.values(fs, n))
    == Http.head.values.cons(hit,
      _u => Http.head.value(name ++ SCon{':', rw}, n),
      _v => Http.head.values.by(ls, n, n ++ ":")) : List<&2, String>}

def one_value(hit, n, name, rw, fs, ls, eh, ih):
  match hit:
    case False{}:
      ih
    case True{}:
      %Equal.sym(String, String.drop(name ++ SCon{':', rw},
          Nat.add(String.length(n), 1n)), rw, drops(n, name, rw, eh)) :
        {Http.field.value(rw) <> Head.values(fs, n)
          == Http.field.value(_) <> Http.head.values(ls, n) : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>,
        z => Http.field.value(rw) <> z, Head.values(fs, n),
        Http.head.values(ls, n), ih)

# what is asked of the lines of fields, and of the fields
def Same(+ls: List<&2, String>, +n: String) -> Type:
  {Head.values(Http.head.list(ls), n) == Http.head.values(ls, n)
    : List<&2, String>} &
  {Http.head.unnamed(ls) == False{} : Bool}

law line_values:
  for +h: String
  for +t: List<&2, String>
  for +n: String
  for +x: Char
  for +s: String
  for +rw: String
  for +c: {colonless(n) == True{} : Bool}
  for +el: {h == SCon{x, s} ++ SCon{':', rw} : String}
  for +tk: {Scan.toks(SCon{x, s}) == True{} : Bool}
  for +et: {String.trim(rw) == Http.field.value(rw) : String}
  for +ef: {Http.field.folded(Http.field.value(rw)) == False{} : Bool}
  for +ev: {Head.values(Http.head.list(t), n) == Http.head.values(t, n)
    : List<&2, String>}
  for +eu: {Http.head.unnamed(t) == False{} : Bool}
  Same(h <> t, n)

def line_values(h, t, n, x, s, rw, c, el, tk, et, ef, ev, eu):
  +name = {SCon{x, s} : String}
  +line = name ++ SCon{':', rw}
  +named = {(tk, {==}) : Scan.Named(name)}
  +fs = Http.head.list(t)
  +v = Http.field.value(rw)
  +evalues = {(%Equal.sym(Maybe<&2, Http.Header>, Http.head.line(line),
      Some{Http.H{name, v}}, field(name, rw, named, et, ef)) :
        {Head.values(Http.head.cons(_, fs), n)
          == Http.head.values(line <> t, n) : List<&2, String>}
    %Equal.sym(Bool, Http.head.opens(n ++ ":", line), Head.named(n, name),
      opens(n, name, rw, c, tk)) :
      {Next.next.value(Head.named(n, name), v, Head.values(fs, n))
        == Http.head.values.cons(_, _u => Http.head.value(line, n),
          _v => Http.head.values.by(t, n, n ++ ":")) : List<&2, String>}
    one_value(Head.named(n, name), n, name, rw, fs, t, {==}, ev))
    : {Head.values(Http.head.list(line <> t), n)
      == Http.head.values(line <> t, n) : List<&2, String>}}
  +eunnamed = {(%Equal.sym(Bool, Http.line.named(line), True{},
      has_name(name, rw, named)) :
      {Bool.or(Bool.not(_), Http.head.unnamed(t)) == False{} : Bool}
    eu) : {Http.head.unnamed(line <> t) == False{} : Bool}}
  %Equal.sym(String, h, line, el) : Same(_ <> t, n)
  (evalues, eunnamed)

# what is asked of the lines of fields, and of the fields: every name a server
# looks up, and that no line is without one
def Asked(+ls: List<&2, String>) -> Type:
  Same(ls, "host") & Same(ls, "transfer-encoding") &
  Same(ls, "content-length") & Same(ls, "connection") & Same(ls, "expect")

law good_values:
  for +h: String
  for +t: List<&2, String>
  for good: Scan.Good(h)
  for ih: Asked(t)
  Asked(h <> t)

def good_values(h, t, good, ih):
  (+x, g1) = good
  (+s, g2) = g1
  (+rw, g3) = g2
  (+el, g4) = g3
  (+tk, g5) = g4
  (+et, folded) = g5
  (host, i1) = ih
  (ev1, eu1) = host
  (te, i2) = i1
  (ev2, eu2) = te
  (cl, i3) = i2
  (ev3, eu3) = cl
  (conn, expect) = i3
  (ev4, eu4) = conn
  (ev5, eu5) = expect
  +ef = {folded
    : {Http.field.folded(Http.field.value(rw)) == False{} : Bool}}
  (line_values(h, t, "host", x, s, rw, {==}, el, tk, et, ef, ev1, eu1),
    (line_values(h, t, "transfer-encoding", x, s, rw, {==}, el, tk, et, ef,
        ev2, eu2),
      (line_values(h, t, "content-length", x, s, rw, {==}, el, tk, et, ef,
          ev3, eu3),
        (line_values(h, t, "connection", x, s, rw, {==}, el, tk, et, ef, ev4,
            eu4),
          line_values(h, t, "expect", x, s, rw, {==}, el, tk, et, ef, ev5,
            eu5)))))

# LAW: the fields of good lines, looked up by name, are the lines', and none
# of the lines is without a name
law same:
  for ls: List<&2, String>
  for all: Scan.All(ls)
  Asked(ls)

def same(ls, all):
  match ls:
    case []:
      (({==}, {==}), (({==}, {==}), (({==}, {==}),
        (({==}, {==}), ({==}, {==})))))
    case +h <> +t:
      (good, more) = all
      good_values(h, t, good, same(t, more))

# --- the four readings, once what the pass found is known of the lines ---

# the four things a server takes from a head, as laws/HeadReadInOnePass.bend
# states them
def Ahead(+before: String, +r: Head.Read) -> Type:
  {Held.held.ahead.of(Held.Head{before, String.lines(before),
      Http.head.fault.quick(before, String.lines(before))})
    == Head.ahead(r) : Held.Ahead}

def Old(+before: String, +r: Head.Read) -> Type:
  {Step.step.old(String.lines(before)) == Head.old(r) : Bool}

def Heard(+before: String, +r: Head.Read) -> Type:
  @after: String ->
    {Held.held.alone.of(Held.Head{before, String.lines(before),
        Http.head.fault.quick(before, String.lines(before))}, after)
      == Head.heard(r, after) : Step.Heard}

def Whole(+before: String, +r: Head.Read) -> Type:
  @at: U32 -> @size: Nat -> @body: Bytes.Bytes -> @left: String ->
    {Held.held.whole(Held.Want{before, String.lines(before), at, size}, body,
        left)
      == Head.whole(r, body, left) : Held.Held}

def Clean(+before: String) -> Type:
  {Http.head.fault.quick(before, String.lines(before)) == None{}
    : Maybe<&2, String>}

def Expects(+before: String, +r: Head.Read) -> Type:
  {Expect.expect.head(before, String.lines(before), "") == Head.expects(r)
    : Bool}

def Chunked(+before: String, +r: Head.Read) -> Type:
  {Held.held.chunked(Held.Head{before, String.lines(before),
      Http.head.fault.quick(before, String.lines(before))})
    == Head.chunked(r) : Bool}

def Chunks(+before: String, +r: Head.Read) -> Type:
  @at: U32 -> @size: Nat -> @body: Bytes.Bytes -> @left: Maybe<&2, String> ->
    {Held.held.chunked.whole(Held.Want{before, String.lines(before), at, size},
        body, left)
      == Head.chunks(r, body, left) : Held.Held}

def Rest0(+before: String, +r: Head.Read) -> Type:
  Expects(before, r) & Chunked(before, r) & Chunks(before, r)

def Rest1(+before: String, +r: Head.Read) -> Type:
  Whole(before, r) & Clean(before) & Rest0(before, r)

def Rest2(+before: String, +r: Head.Read) -> Type:
  Heard(before, r) & Rest1(before, r)

def Rest3(+before: String, +r: Head.Read) -> Type:
  Old(before, r) & Rest2(before, r)

def Four(+before: String, +r: Head.Read) -> Type:
  Ahead(before, r) & Rest3(before, r)

law and_true:
  for a: Bool
  {Bool.and(a, True{}) == a : Bool}

def and_true(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# whether the connection goes on, both ways
law lined:
  for +before: String
  for +first: String
  for +rest: List<&2, String>
  for +version: String
  for +ev: {Http.version.of(first) == version : String}
  for +ec: {Head.values(Http.head.list(rest), "connection")
    == Http.head.values(rest, "connection") : List<&2, String>}
  for +el: {Next.next.lines(before, False{}) == True{} : Bool}
  for left: Unit -> Maybe<&2, String>
  {Next.next.lined.by(before, first <> rest, left)
    == Head.after.of(version, Http.head.list(rest), left) : Next.Next}

def lined(before, first, rest, version, ev, ec, el, left):
  +conn = Http.head.values(rest, "connection")
  +asked = Next.next.asked(version, conn)
  +clear = Equal.trans(Bool, Next.next.clear(before),
    Next.next.lines(before, False{}), True{}, Walked.clear(before), el)
  %Equal.sym(String, Http.version.of(first), version, ev) :
    {Next.next.when(Bool.and(Next.next.asked(_, conn),
        Next.next.clear(before)), String.eq(_, "HTTP/1.0"), left)
      == Head.after.of(version, Http.head.list(rest), left) : Next.Next}
  %Equal.sym(Bool, Next.next.clear(before), True{}, clear) :
    {Next.next.when(Bool.and(asked, _), String.eq(version, "HTTP/1.0"), left)
      == Head.after.of(version, Http.head.list(rest), left) : Next.Next}
  %Equal.sym(Bool, Bool.and(asked, True{}), asked, and_true(asked)) :
    {Next.next.when(_, String.eq(version, "HTTP/1.0"), left)
      == Head.after.of(version, Http.head.list(rest), left) : Next.Next}
  %Equal.sym(List<&2, String>,
    Head.values(Http.head.list(rest), "connection"), conn, ec) :
    {Next.next.when(asked, String.eq(version, "HTTP/1.0"), left)
      == Next.next.when(Next.next.asked(version, _),
        String.eq(version, "HTTP/1.0"), left) : Next.Next}
  {==}

# the same, of a request that may be a bad one
law followed:
  for bad: Bool
  for +before: String
  for +first: String
  for +rest: List<&2, String>
  for +version: String
  for +after: String
  for +ev: {Http.version.of(first) == version : String}
  for +ec: {Head.values(Http.head.list(rest), "connection")
    == Http.head.values(rest, "connection") : List<&2, String>}
  for +el: {Next.next.lines(before, False{}) == True{} : Bool}
  {Next.next.of(bad, before, first <> rest, after)
    == Head.after.if(bad, version, Http.head.list(rest),
      Http.head.values(rest, "transfer-encoding"),
      Http.head.values(rest, "content-length"), after) : Next.Next}

def followed(bad, before, first, rest, version, after, ev, ec, el):
  match bad:
    case True{}:
      {==}
    case False{}:
      lined(before, first, rest, version, ev, ec, el,
        _u => Next.next.left(Http.head.values(rest, "transfer-encoding"),
          Http.head.values(rest, "content-length"), Next.next.most(), after))

# the two ways of saying what is wrong with a Transfer-Encoding
law coded_same:
  for old: Bool
  for +rest: List<&2, String>
  {Head.coded(old, Http.head.values(rest, "transfer-encoding"))
    == Http.coding.fault(old, rest) : Maybe<&2, String>}

def coded_same(old, rest):
  match old:
    case True{}:
      {==}
    case False{}:
      {==}

# a head the pass reads and takes is refused for nothing
law unrefused:
  for +before: String
  for +first: String
  for +rest: List<&2, String>
  for +method: String
  for +target: String
  for +raw: String
  for +version: String
  for +ev: {Http.first(String.split(raw, '\r')) == version : String}
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +ew: {String.split(first, ' ') == [method, target, raw]
    : List<&2, String>}
  for +ef: {Head.fault([method, target, raw], version,
      Http.head.values(rest, "host"),
      Http.head.values(rest, "transfer-encoding"))
    == None{} : Maybe<&2, String>}
  for +eu: {Http.head.unnamed(rest) == False{} : Bool}
  for +es: {Http.head.stray(before, False{}) == False{} : Bool}
  for +eo: {Http.head.folded(before, False{}) == False{} : Bool}
  {Http.head.fault.quick(before, first <> rest) == None{}
    : Maybe<&2, String>}

def unrefused(
  before,
  first,
  rest,
  method,
  target,
  raw,
  version,
  ev,
  eg,
  ew,
  ef,
  eu,
  es,
  eo
):
  +ls = {first <> rest : List<&2, String>}
  +words = {[method, target, raw] : List<&2, String>}
  +te = Http.head.values(rest, "transfer-encoding")
  +old = String.eq(version, "HTTP/1.0")
  +hosts = Http.head.values(rest, "host")
  %Equal.sym(Maybe<&2, String>, Http.head.fault.quick(before, ls),
    Http.head.fault.of(before, ls), Walked.fault(before, ls)) :
    {_ == None{} : Maybe<&2, String>}
  %Equal.sym(Bool, Http.head.stray(before, False{}), False{}, es) :
    {Http.fault.or(Http.fault.when(_,
        "the request head has a CR without an LF, or a NUL"),
      _u => Http.fault.or(Http.fault.when(
        Http.head.folded(before, False{}),
        "a header line starts with whitespace"),
        _v => Http.head.fault.lines(ls))) == None{} : Maybe<&2, String>}
  %Equal.sym(Bool, Http.head.folded(before, False{}), False{}, eo) :
    {Http.fault.or(Http.fault.when(_, "a header line starts with whitespace"),
      _v => Http.head.fault.lines(ls)) == None{} : Maybe<&2, String>}
  %Equal.sym(List<&2, String>, String.split(first, ' '), words, ew) :
    {Http.fault.or(Http.fault.when(Http.head.unnamed(rest),
        "a header line is not a name, a colon and a value"),
      _u => Http.fault.or(Http.host.fault(
          Http.first(String.split(Http.third(_), '\r')), hosts),
        _v => Http.head.fault.more(_,
          Http.first(String.split(Http.third(_), '\r')), rest)))
      == None{} : Maybe<&2, String>}
  %Equal.sym(Bool, Http.head.unnamed(rest), False{}, eu) :
    {Http.fault.or(Http.fault.when(_,
        "a header line is not a name, a colon and a value"),
      _u => Http.fault.or(Http.host.fault(
          Http.first(String.split(raw, '\r')), hosts),
        _v => Http.head.fault.more(words,
          Http.first(String.split(raw, '\r')), rest)))
      == None{} : Maybe<&2, String>}
  %Equal.sym(String, Http.first(String.split(raw, '\r')), version, ev) :
    {Http.fault.or(Http.host.fault(_, hosts),
      _v => Http.head.fault.more(words, _, rest))
      == None{} : Maybe<&2, String>}
  %coded_same(old, rest) :
    {Http.fault.or(Http.host.fault(version, hosts),
      _v => Http.fault.or(_,
        _w => Http.fault.or(Http.fault.when(Bool.not(Http.line.words(words)),
          "the request line is not a method, a target and an HTTP/1 version"),
          _x => Http.fault.when(Nat.is_lt(1n, Http.coding.count(te)),
            "Transfer-Encoding has a coding beside chunked"))))
      == None{} : Maybe<&2, String>}
  ef

# the request of a head with nothing to wait for
law heard.of:
  for +before: String
  for +first: String
  for +rest: List<&2, String>
  for +method: String
  for +target: String
  for +raw: String
  for +version: String
  for +after: String
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +ew: {String.split(first, ' ') == [method, target, raw]
    : List<&2, String>}
  for +et: {Http.target.origin(target) == True{} : Bool}
  for +eq: {Http.head.fault.quick(before, first <> rest) == None{}
    : Maybe<&2, String>}
  for +ev: {Http.version.of(first) == version : String}
  for +ec: {Head.values(Http.head.list(rest), "connection")
    == Http.head.values(rest, "connection") : List<&2, String>}
  for +el: {Next.next.lines(before, False{}) == True{} : Bool}
  {Held.held.alone.of(Held.Head{before, String.lines(before),
      Http.head.fault.quick(before, String.lines(before))}, after)
    == Head.heard(Head.Read{method, target, version, Http.head.list(rest),
      Http.head.values(rest, "transfer-encoding"),
      Http.head.values(rest, "content-length"),
      Held.held.framed(Step.step.frame(
        Http.coding.read(Http.head.values(rest, "transfer-encoding")),
        Http.head.values(rest, "content-length")))}, after) : Step.Heard}

def heard.of(
  before,
  first,
  rest,
  method,
  target,
  raw,
  version,
  after,
  eg,
  ew,
  et,
  eq,
  ev,
  ec,
  el
):
  +ls = {first <> rest : List<&2, String>}
  +words = {[method, target, raw] : List<&2, String>}
  +fs = Http.head.list(rest)
  +te = Http.head.values(rest, "transfer-encoding")
  +cl = Http.head.values(rest, "content-length")
  +coding = Http.coding.read(te)
  +req = {Http.ask.frame(method, target, fs, coding, cl, after)
    : Http.Request}
  +bad = Step.step.bad(req)
  +goal = {Head.heard(Head.Read{method, target, version, fs, te, cl,
    Held.held.framed(Step.step.frame(coding, cl))}, after) : Step.Heard}
  %Equal.sym(List<&2, String>, String.lines(before), ls, eg) :
    {Held.held.alone.of(Held.Head{before, _,
        Http.head.fault.quick(before, _)}, after) == goal : Step.Heard}
  %Equal.sym(Maybe<&2, String>, Http.head.fault.quick(before, ls), None{},
    eq) :
    {Held.held.alone.of(Held.Head{before, ls, _}, after) == goal : Step.Heard}
  %Equal.sym(List<&2, String>, String.split(first, ' '), words, ew) :
    {Step.step.asked.of(Http.ask.parts(_, rest, after), before, ls, after)
      == goal : Step.Heard}
  %Equal.sym(Bool, Http.target.origin(target), True{}, et) :
    {Step.step.asked.of(Http.ask.origin(method, target, rest, after,
        Http.target.form(method, target, _)), before, ls, after)
      == goal : Step.Heard}
  %Equal.sym(Bool, Http.target.origin(target), True{}, et) :
    {Step.step.asked.of(Http.ask.aimed(method, Http.target.taken(_, method,
        target, fs), rest, after), before, ls, after) == goal : Step.Heard}
  %followed(bad, before, first, rest, version, after, ev, ec, el) :
    {Step.Asked{req, Next.next.of(bad, before, ls, after)}
      == Step.Asked{req, _} : Step.Heard}
  {==}

# what is held of a request whose body has arrived
law whole.of:
  for +before: String
  for +first: String
  for +rest: List<&2, String>
  for +method: String
  for +target: String
  for +raw: String
  for +version: String
  for +at: U32
  for +size: Nat
  for body: Bytes.Bytes
  for +left: String
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +ew: {String.split(first, ' ') == [method, target, raw]
    : List<&2, String>}
  for +et: {Http.target.origin(target) == True{} : Bool}
  for +ev: {Http.version.of(first) == version : String}
  for +ec: {Head.values(Http.head.list(rest), "connection")
    == Http.head.values(rest, "connection") : List<&2, String>}
  for +el: {Next.next.lines(before, False{}) == True{} : Bool}
  {Held.held.whole(Held.Want{before, String.lines(before), at, size}, body,
      left)
    == Head.whole(Head.Read{method, target, version, Http.head.list(rest),
      Http.head.values(rest, "transfer-encoding"),
      Http.head.values(rest, "content-length"),
      Held.held.framed(Step.step.frame(
        Http.coding.read(Http.head.values(rest, "transfer-encoding")),
        Http.head.values(rest, "content-length")))}, body, left) : Held.Held}

def whole.of(
  before,
  first,
  rest,
  method,
  target,
  raw,
  version,
  at,
  size,
  body,
  left,
  eg,
  ew,
  et,
  ev,
  ec,
  el
):
  +ls = {first <> rest : List<&2, String>}
  +words = {[method, target, raw] : List<&2, String>}
  +fs = Http.head.list(rest)
  +te = Http.head.values(rest, "transfer-encoding")
  +cl = Http.head.values(rest, "content-length")
  +old = String.eq(version, "HTTP/1.0")
  +req = {Http.Request{method, target, fs, ""} : Http.Request}
  %Equal.sym(List<&2, String>, String.lines(before), ls, eg) :
    {Held.held.whole(Held.Want{before, _, at, size}, body, left)
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Held.held.left(te, cl, left)), old, ""} : Held.Held}
  %Equal.sym(List<&2, String>, String.split(first, ' '), words, ew) :
    {Held.held.whole.of(Held.held.parts(_, rest), body, Step.step.old(ls),
        before, ls, left)
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Held.held.left(te, cl, left)), old, ""} : Held.Held}
  %Equal.sym(Bool, Http.target.origin(target), True{}, et) :
    {Held.held.whole.of(Held.held.origin(method, target, rest,
        Http.target.form(method, target, _)), body, Step.step.old(ls), before,
        ls, left)
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Held.held.left(te, cl, left)), old, ""} : Held.Held}
  %Equal.sym(Bool, Http.target.origin(target), True{}, et) :
    {Held.held.whole.of(Held.held.aimed(method, Http.target.taken(_, method,
        target, fs)), body, Step.step.old(ls), before, ls, left)
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Held.held.left(te, cl, left)), old, ""} : Held.Held}
  %Equal.sym(String, Http.version.of(first), version, ev) :
    {Held.Held{req, body, Next.next.lined.by(before, ls,
          _u => Held.held.left(te, cl, left)), String.eq(_, "HTTP/1.0"), ""}
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Held.held.left(te, cl, left)), old, ""} : Held.Held}
  %lined(before, first, rest, version, ev, ec, el,
    _u => Held.held.left(te, cl, left)) :
    {Held.Held{req, body, Next.next.lined.by(before, ls,
          _u => Held.held.left(te, cl, left)), old, ""}
      == Held.Held{req, body, _, old, ""} : Held.Held}
  {==}

# whether 100 Continue is owed
law expects.of:
  for +before: String
  for +first: String
  for +rest: List<&2, String>
  for +method: String
  for +target: String
  for +raw: String
  for +version: String
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +eq: {Http.head.fault.quick(before, first <> rest) == None{}
    : Maybe<&2, String>}
  for +ev: {Http.version.of(first) == version : String}
  for +ex: {Head.values(Http.head.list(rest), "expect")
    == Http.head.values(rest, "expect") : List<&2, String>}
  Expects(before, Head.Read{method, target, version, Http.head.list(rest),
    Http.head.values(rest, "transfer-encoding"),
    Http.head.values(rest, "content-length"),
    Held.held.framed(Step.step.frame(
      Http.coding.read(Http.head.values(rest, "transfer-encoding")),
      Http.head.values(rest, "content-length")))})

def expects.of(
  before,
  first,
  rest,
  method,
  target,
  raw,
  version,
  eg,
  eq,
  ev,
  ex
):
  +ls = {first <> rest : List<&2, String>}
  +te = Http.head.values(rest, "transfer-encoding")
  +cl = Http.head.values(rest, "content-length")
  +asked = Http.head.values(rest, "expect")
  +waits = Head.waits(te, cl)
  +eof = {Equal.trans(Maybe<&2, String>, Http.head.fault.of(before, ls),
    Http.head.fault.quick(before, ls), None{},
    Equal.sym(Maybe<&2, String>, Http.head.fault.quick(before, ls),
      Http.head.fault.of(before, ls), Walked.fault(before, ls)), eq)
    : {Http.head.fault.of(before, ls) == None{} : Maybe<&2, String>}}
  +goal = {Safe.all.step(waits,
    _u => Safe.all.step(String.eq(version, "HTTP/1.1"),
      _v => Next.next.option(Head.values(Http.head.list(rest), "expect"),
        "100-continue"))) : Bool}
  %Equal.sym(List<&2, String>, String.lines(before), ls, eg) :
    {Expect.expect.head(before, _, "") == goal : Bool}
  %Equal.sym(Maybe<&2, String>, Http.head.fault.of(before, ls), None{}, eof) :
    {Safe.all.step(Safe.all.step(True{},
        _u => Bool.not(Step.step.settled(
          Http.hear.body(Step.step.frame.head(_, ls), "")))),
      _v => Expect.expect.asked(ls)) == goal : Bool}
  %Equal.sym(String, Http.version.of(first), version, ev) :
    {Safe.all.step(waits,
      _v => Safe.all.step(String.eq(_, "HTTP/1.1"),
        _w => Next.next.option(asked, "100-continue"))) == goal : Bool}
  %Equal.sym(List<&2, String>, Head.values(Http.head.list(rest), "expect"),
    asked, ex) :
    {Safe.all.step(waits,
        _v => Safe.all.step(String.eq(version, "HTTP/1.1"),
          _w => Next.next.option(asked, "100-continue")))
      == Safe.all.step(waits,
        _u => Safe.all.step(String.eq(version, "HTTP/1.1"),
          _v => Next.next.option(_, "100-continue"))) : Bool}
  {==}

# whether it is chunked
law chunked.of:
  for +before: String
  for +first: String
  for +rest: List<&2, String>
  for +method: String
  for +target: String
  for +raw: String
  for +version: String
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +eq: {Http.head.fault.quick(before, first <> rest) == None{}
    : Maybe<&2, String>}
  Chunked(before, Head.Read{method, target, version, Http.head.list(rest),
    Http.head.values(rest, "transfer-encoding"),
    Http.head.values(rest, "content-length"),
    Held.held.framed(Step.step.frame(
      Http.coding.read(Http.head.values(rest, "transfer-encoding")),
      Http.head.values(rest, "content-length")))})

def chunked.of(before, first, rest, method, target, raw, version, eg, eq):
  +ls = {first <> rest : List<&2, String>}
  +goal = {Held.held.chunked.of(Step.step.frame(
    Http.coding.read(Http.head.values(rest, "transfer-encoding")),
    Http.head.values(rest, "content-length"))) : Bool}
  %Equal.sym(List<&2, String>, String.lines(before), ls, eg) :
    {Held.held.chunked(Held.Head{before, _,
        Http.head.fault.quick(before, _)}) == goal : Bool}
  %Equal.sym(Maybe<&2, String>, Http.head.fault.quick(before, ls), None{},
    eq) :
    {Held.held.chunked(Held.Head{before, ls, _}) == goal : Bool}
  {==}

# what is held of a chunked request
law chunks.of:
  for +before: String
  for +first: String
  for +rest: List<&2, String>
  for +method: String
  for +target: String
  for +raw: String
  for +version: String
  for +at: U32
  for +size: Nat
  for body: Bytes.Bytes
  for +left: Maybe<&2, String>
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +ew: {String.split(first, ' ') == [method, target, raw]
    : List<&2, String>}
  for +et: {Http.target.origin(target) == True{} : Bool}
  for +ev: {Http.version.of(first) == version : String}
  for +ec: {Head.values(Http.head.list(rest), "connection")
    == Http.head.values(rest, "connection") : List<&2, String>}
  for +el: {Next.next.lines(before, False{}) == True{} : Bool}
  {Held.held.chunked.whole(Held.Want{before, String.lines(before), at, size},
      body, left)
    == Head.chunks(Head.Read{method, target, version, Http.head.list(rest),
      Http.head.values(rest, "transfer-encoding"),
      Http.head.values(rest, "content-length"),
      Held.held.framed(Step.step.frame(
        Http.coding.read(Http.head.values(rest, "transfer-encoding")),
        Http.head.values(rest, "content-length")))}, body, left) : Held.Held}

def chunks.of(
  before,
  first,
  rest,
  method,
  target,
  raw,
  version,
  at,
  size,
  body,
  left,
  eg,
  ew,
  et,
  ev,
  ec,
  el
):
  +ls = {first <> rest : List<&2, String>}
  +words = {[method, target, raw] : List<&2, String>}
  +fs = Http.head.list(rest)
  +te = Http.head.values(rest, "transfer-encoding")
  +cl = Http.head.values(rest, "content-length")
  +old = String.eq(version, "HTTP/1.0")
  +req = {Http.Request{method, target, fs, ""} : Http.Request}
  %Equal.sym(List<&2, String>, String.lines(before), ls, eg) :
    {Held.held.chunked.whole(Held.Want{before, _, at, size}, body, left)
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Next.next.chunked(te, cl, left)), old, ""} : Held.Held}
  %Equal.sym(List<&2, String>, String.split(first, ' '), words, ew) :
    {Held.held.chunked.of.req(Held.held.parts(_, rest), body,
        Step.step.old(ls), before, ls, left)
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Next.next.chunked(te, cl, left)), old, ""} : Held.Held}
  %Equal.sym(Bool, Http.target.origin(target), True{}, et) :
    {Held.held.chunked.of.req(Held.held.origin(method, target, rest,
        Http.target.form(method, target, _)), body, Step.step.old(ls), before,
        ls, left)
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Next.next.chunked(te, cl, left)), old, ""} : Held.Held}
  %Equal.sym(Bool, Http.target.origin(target), True{}, et) :
    {Held.held.chunked.of.req(Held.held.aimed(method, Http.target.taken(_,
        method, target, fs)), body, Step.step.old(ls), before, ls, left)
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Next.next.chunked(te, cl, left)), old, ""} : Held.Held}
  %Equal.sym(String, Http.version.of(first), version, ev) :
    {Held.Held{req, body, Next.next.lined.by(before, ls,
          _u => Next.next.chunked(te, cl, left)), String.eq(_, "HTTP/1.0"), ""}
      == Held.Held{req, body, Head.after.of(version, fs,
        _u => Next.next.chunked(te, cl, left)), old, ""} : Held.Held}
  %lined(before, first, rest, version, ev, ec, el,
    _u => Next.next.chunked(te, cl, left)) :
    {Held.Held{req, body, Next.next.lined.by(before, ls,
          _u => Next.next.chunked(te, cl, left)), old, ""}
      == Held.Held{req, body, _, old, ""} : Held.Held}
  {==}

# the four, of a head whose first line is a method, a path and a version
law taken:
  for +before: String
  for +first: String
  for +rest: List<&2, String>
  for +method: String
  for +target: String
  for +raw: String
  for +version: String
  for +ev: {Http.first(String.split(raw, '\r')) == version : String}
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +ew: {String.split(first, ' ') == [method, target, raw]
    : List<&2, String>}
  for +et: {Http.target.origin(target) == True{} : Bool}
  for +eq: {Http.head.fault.quick(before, first <> rest) == None{}
    : Maybe<&2, String>}
  for +ec: {Head.values(Http.head.list(rest), "connection")
    == Http.head.values(rest, "connection") : List<&2, String>}
  for +ex: {Head.values(Http.head.list(rest), "expect")
    == Http.head.values(rest, "expect") : List<&2, String>}
  for +el: {Next.next.lines(before, False{}) == True{} : Bool}
  Four(before, Head.Read{method, target, version, Http.head.list(rest),
    Http.head.values(rest, "transfer-encoding"),
    Http.head.values(rest, "content-length"),
    Held.held.framed(Step.step.frame(
      Http.coding.read(Http.head.values(rest, "transfer-encoding")),
      Http.head.values(rest, "content-length")))})

def taken(
  before,
  first,
  rest,
  method,
  target,
  raw,
  version,
  ev,
  eg,
  ew,
  et,
  eq,
  ec,
  ex,
  el
):
  +ls = {first <> rest : List<&2, String>}
  +words = {[method, target, raw] : List<&2, String>}
  +fs = Http.head.list(rest)
  +te = Http.head.values(rest, "transfer-encoding")
  +cl = Http.head.values(rest, "content-length")
  +coding = Http.coding.read(te)
  +ahead = Held.held.framed(Step.step.frame(coding, cl))
  +r = {Head.Read{method, target, version, fs, te, cl, ahead} : Head.Read}
  +eversion = {(%Equal.sym(List<&2, String>, String.split(first, ' '), words,
      ew) :
      {Http.first(String.split(Http.third(_), '\r')) == version : String}
    ev) : {Http.version.of(first) == version : String}}
  +a = {(%Equal.sym(List<&2, String>, String.lines(before), ls, eg) :
      {Held.held.ahead.of(Held.Head{before, _,
          Http.head.fault.quick(before, _)}) == Head.ahead(r) : Held.Ahead}
    %Equal.sym(Maybe<&2, String>, Http.head.fault.quick(before, ls), None{},
      eq) :
      {Held.held.ahead.of(Held.Head{before, ls, _}) == Head.ahead(r)
        : Held.Ahead}
    {==}) : {Held.held.ahead.of(Held.Head{before, String.lines(before),
      Http.head.fault.quick(before, String.lines(before))})
    == Head.ahead(r) : Held.Ahead}}
  +eold = {(%Equal.sym(String, Http.version.of(first), version, eversion) :
      {String.eq(_, "HTTP/1.0") == String.eq(version, "HTTP/1.0") : Bool}
    {==}) : {Step.step.old(ls) == Head.old(r) : Bool}}
  +b = {(%Equal.sym(List<&2, String>, String.lines(before), ls, eg) :
      {Step.step.old(_) == Head.old(r) : Bool}
    eold) : {Step.step.old(String.lines(before)) == Head.old(r) : Bool}}
  +clean = {(%Equal.sym(List<&2, String>, String.lines(before), ls, eg) :
      {Http.head.fault.quick(before, _) == None{} : Maybe<&2, String>}
    eq) : {Http.head.fault.quick(before, String.lines(before)) == None{}
      : Maybe<&2, String>}}
  (a, (b, (after => heard.of(before, first, rest, method, target, raw,
      version, after, eg, ew, et, eq, eversion, ec, el),
    (at => size => body => left => whole.of(before, first, rest, method,
        target, raw, version, at, size, body, left, eg, ew, et, eversion, ec,
        el),
      (clean, (expects.of(before, first, rest, method, target, raw, version,
          eg, eq, eversion, ex),
        (chunked.of(before, first, rest, method, target, raw, version, eg, eq),
          at => size => body => left => chunks.of(before, first, rest, method,
            target, raw, version, at, size, body, left, eg, ew, et, eversion,
            ec, el))))))))

# --- from the pass's reading to the lines ---

# the request a reading holds, when it holds one
def read.get(m: Maybe<&2, Head.Read>, other: Head.Read) -> Head.Read:
  match m:
    case None{}:
      other
    case Some{r}:
      r

def has(m: Maybe<&2, Head.Read>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_r}:
      True{}

# nothing is not a request
law unread:
  for -P: Type
  for -r: Head.Read
  for -m: Maybe<&2, Head.Read>
  for e: {Some{r} == m : Maybe<&2, Head.Read>}
  for h: {has(m) == False{} : Bool}
  P

def unread(P, r, m, e, h):
  M1.eq.bit.absurd(&1, P, Equal.sym(Bool, True{}, False{}, Equal.trans(Bool,
    True{}, has(m), False{},
    Equal.cong(Maybe<&2, Head.Read>, Bool, x => has(x), Some{r}, m, e), h)))

# the four, once it is known whether the head is taken
law judged:
  for ok: Bool
  for +before: String
  for +r: Head.Read
  for +first: String
  for +rest: List<&2, String>
  for +method: String
  for +target: String
  for +raw: String
  for +version: String
  for +ev: {Http.first(String.split(raw, '\r')) == version : String}
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +ew: {String.split(first, ' ') == [method, target, raw]
    : List<&2, String>}
  for +eok: {Bool.and(Http.target.origin(target), Head.sound(Head.fault(
    [method, target, raw], version, Http.head.values(rest, "host"),
    Http.head.values(rest, "transfer-encoding")))) == ok : Bool}
  for +ec: {Head.values(Http.head.list(rest), "connection")
    == Http.head.values(rest, "connection") : List<&2, String>}
  for +ex: {Head.values(Http.head.list(rest), "expect")
    == Http.head.values(rest, "expect") : List<&2, String>}
  for +eu: {Http.head.unnamed(rest) == False{} : Bool}
  for +es: {Http.head.stray(before, False{}) == False{} : Bool}
  for +eo: {Http.head.folded(before, False{}) == False{} : Bool}
  for +el: {Next.next.lines(before, False{}) == True{} : Bool}
  for +e: {Some{r} == Head.read.when(ok, Head.Read{method, target, version,
    Http.head.list(rest), Http.head.values(rest, "transfer-encoding"),
    Http.head.values(rest, "content-length"),
    Held.held.framed(Step.step.frame(
      Http.coding.read(Http.head.values(rest, "transfer-encoding")),
      Http.head.values(rest, "content-length")))}) : Maybe<&2, Head.Read>}
  Four(before, r)

# a reason there is none of
law no_reason:
  for m: Maybe<&2, String>
  for e: {Head.sound(m) == True{} : Bool}
  {m == None{} : Maybe<&2, String>}

def no_reason(m, e):
  match m:
    case None{}:
      {==}
    case Some{why}:
      M1.eq.bit.absurd(&2, {Some{why} == None{} : Maybe<&2, String>}, e)

def judged(
  ok,
  before,
  r,
  first,
  rest,
  method,
  target,
  raw,
  version,
  ev,
  eg,
  ew,
  eok,
  ec,
  ex,
  eu,
  es,
  eo,
  el,
  e
):
  match ok:
    case False{}:
      unread(Four(before, r), r, None{}, e, {==})
    case True{}:
      +te = Http.head.values(rest, "transfer-encoding")
      +cl = Http.head.values(rest, "content-length")
      +hosts = Http.head.values(rest, "host")
      +why = Head.fault([method, target, raw], version, hosts, te)
      +read = {Head.Read{method, target, version, Http.head.list(rest), te, cl,
        Held.held.framed(Step.step.frame(Http.coding.read(te), cl))}
        : Head.Read}
      +et = M1.eq.and.left(Http.target.origin(target), Head.sound(why), eok)
      +ef = no_reason(why,
        M1.eq.and.right(Http.target.origin(target), Head.sound(why), eok))
      +eq = unrefused(before, first, rest, method, target, raw, version, ev,
        eg, ew, ef, eu, es, eo)
      +er = {Equal.cong(Maybe<&2, Head.Read>, Head.Read,
        z => read.get(z, r), Some{r}, Some{read}, e) : {r == read : Head.Read}}
      %Equal.sym(Head.Read, r, read, er) : Four(before, _)
      taken(before, first, rest, method, target, raw, version, ev, eg, ew, et,
        eq, ec, ex, el)

# the four, given the words of the first line
law worded:
  for words: List<&2, String>
  for +before: String
  for +r: Head.Read
  for +first: String
  for +rest: List<&2, String>
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +ew: {String.split(first, ' ') == words : List<&2, String>}
  for all: Scan.All(rest)
  for +es: {Http.head.stray(before, False{}) == False{} : Bool}
  for +eo: {Http.head.folded(before, False{}) == False{} : Bool}
  for +el: {Next.next.lines(before, False{}) == True{} : Bool}
  for +e: {Some{r} == Head.read.words(words, Http.head.list(rest))
    : Maybe<&2, Head.Read>}
  Four(before, r)

# the same, the fields looked up
law looked:
  for +before: String
  for +r: Head.Read
  for +first: String
  for +rest: List<&2, String>
  for +method: String
  for +target: String
  for +raw: String
  for +eg: {String.lines(before) == first <> rest : List<&2, String>}
  for +ew: {String.split(first, ' ') == [method, target, raw]
    : List<&2, String>}
  for asked: Asked(rest)
  for +es: {Http.head.stray(before, False{}) == False{} : Bool}
  for +eo: {Http.head.folded(before, False{}) == False{} : Bool}
  for +el: {Next.next.lines(before, False{}) == True{} : Bool}
  for +e: {Some{r} == Head.read.words([method, target, raw],
    Http.head.list(rest)) : Maybe<&2, Head.Read>}
  Four(before, r)

def looked(
  before,
  r,
  first,
  rest,
  method,
  target,
  raw,
  eg,
  ew,
  asked,
  es,
  eo,
  el,
  e
):
  (host, a1) = asked
  (+eh, unnamed) = host
  (te, a2) = a1
  (+ete, _u1) = te
  (cl, a3) = a2
  (+ecl, _u2) = cl
  (conn, expect) = a3
  (+ec, _u3) = conn
  (+ex, _u4) = expect
  +eu = {unnamed : {Http.head.unnamed(rest) == False{} : Bool}}
  +fs = Http.head.list(rest)
  +words = {[method, target, raw] : List<&2, String>}
  +version = Http.first(String.split(raw, '\r'))
  +vte = Http.head.values(rest, "transfer-encoding")
  +vcl = Http.head.values(rest, "content-length")
  +vh = Http.head.values(rest, "host")
  +ok = Bool.and(Http.target.origin(target),
    Head.sound(Head.fault(words, version, vh, vte)))
  +read = {Head.Read{method, target, version, fs, vte, vcl,
    Held.held.framed(Step.step.frame(Http.coding.read(vte), vcl))}
    : Head.Read}
  +e1 = {(%ete : {Some{r} == Head.read.values(words, method, target, version,
        fs, _, Head.values(fs, "content-length")) : Maybe<&2, Head.Read>}
    e) : {Some{r} == Head.read.values(words, method, target, version, fs, vte,
      Head.values(fs, "content-length")) : Maybe<&2, Head.Read>}}
  +e2 = {(%ecl : {Some{r} == Head.read.values(words, method, target, version,
        fs, vte, _) : Maybe<&2, Head.Read>}
    e1) : {Some{r} == Head.read.values(words, method, target, version, fs, vte,
      vcl) : Maybe<&2, Head.Read>}}
  +e3 = {(%eh : {Some{r} == Head.read.when(Bool.and(
        Http.target.origin(target),
        Head.sound(Head.fault(words, version, _, vte))), read)
      : Maybe<&2, Head.Read>}
    e2) : {Some{r} == Head.read.when(ok, read) : Maybe<&2, Head.Read>}}
  judged(ok, before, r, first, rest, method, target, raw, version, {==}, eg,
    ew, {==}, ec, ex, eu, es, eo, el, e3)

def worded(words, before, r, first, rest, eg, ew, all, es, eo, el, e):
  match words:
    case []:
      unread(Four(before, r), r, None{}, e, {==})
    case Con{_a, Nil{}}:
      unread(Four(before, r), r, None{}, e, {==})
    case Con{_a, Con{_b, Nil{}}}:
      unread(Four(before, r), r, None{}, e, {==})
    case Con{+method, Con{+target, Con{+raw, Nil{}}}}:
      looked(before, r, first, rest, method, target, raw, eg, ew,
        same(rest, all), es, eo, el, e)
    case Con{_a, Con{_b, Con{_c, Con{_d, _more}}}}:
      unread(Four(before, r), r, None{}, e, {==})

# the four, given what the pass said of the head's lines
law lined_up:
  for +before: String
  for +r: Head.Read
  for +first: String
  for +fs: List<&2, Http.Header>
  for +ep: {Some{Head.Parsed{first, fs}} == Head.scan(before)
    : Maybe<&2, Head.Parsed>}
  for +e: {Some{r} == Head.read.words(String.split(first, ' '), fs)
    : Maybe<&2, Head.Read>}
  for found: Scan.Found(Head.Parsed{first, fs}, String.lines(before))
  for seen: Scan.Plain(Head.First{""}, before)
  Four(before, r)

def parsed.first(p: Head.Parsed) -> String:
  Head.Parsed{first, _fs} = p
  first

def parsed.fields(p: Head.Parsed) -> List<&2, Http.Header>:
  Head.Parsed{_first, fs} = p
  fs

def lined_up(before, r, first, fs, ep, e, found, seen):
  (+rest, more) = found
  (+line, both) = more
  (+eg, said) = both
  (+epp, all) = said
  (+es, plain) = seen
  (+eo, +el) = plain
  +efirst = {Equal.cong(Head.Parsed, String, p => parsed.first(p),
    Head.Parsed{first, fs}, Head.Parsed{line, Http.head.list(rest)}, epp)
    : {first == line : String}}
  +efs = {Equal.cong(Head.Parsed, List<&2, Http.Header>, p => parsed.fields(p),
    Head.Parsed{first, fs}, Head.Parsed{line, Http.head.list(rest)}, epp)
    : {fs == Http.head.list(rest) : List<&2, Http.Header>}}
  +eg1 = {(%Equal.sym(String, first, line, efirst) :
      {String.lines(before) == _ <> rest : List<&2, String>}
    eg) : {String.lines(before) == first <> rest : List<&2, String>}}
  +e1 = {(%efs : {Some{r} == Head.read.words(String.split(first, ' '), _)
      : Maybe<&2, Head.Read>}
    e) : {Some{r} == Head.read.words(String.split(first, ' '),
      Http.head.list(rest)) : Maybe<&2, Head.Read>}}
  worded(String.split(first, ' '), before, r, first, rest, eg1, {==}, all, es,
    eo, el, e1)

# the four, given what the pass found
law passed:
  for m: Maybe<&2, Head.Parsed>
  for +before: String
  for +r: Head.Read
  for +em: {m == Head.scan(before) : Maybe<&2, Head.Parsed>}
  for +e: {Some{r} == Head.read.parsed(m) : Maybe<&2, Head.Read>}
  Four(before, r)

def passed(m, before, r, em, e):
  match m:
    case None{}:
      unread(Four(before, r), r, None{}, e, {==})
    case Some{p}:
      Head.Parsed{+first, +fs} = p
      lined_up(before, r, first, fs, em, e,
        Scan.scanned(before, Head.Parsed{first, fs}, em),
        Scan.plain(before, Head.First{""}, Head.Parsed{first, fs}, em))

# the four of every head that is read
law four:
  for +before: String
  for +r: Head.Read
  for +e: {Some{r} == Head.read(before) : Maybe<&2, Head.Read>}
  Four(before, r)

def four(before, r, e):
  passed(Head.scan(before), before, r, {==}, e)

# --- the laws ---

# the parts of the four, each from the one before it
def tail3(
  +before: String,
  +r: Head.Read,
  all: Four(before, r)
) -> Rest2(before, r):
  pair.two(Old(before, r), Rest2(before, r),
    pair.two(Ahead(before, r), Rest3(before, r), all))

def tail1(
  +before: String,
  +r: Head.Read,
  all: Four(before, r)
) -> Rest1(before, r):
  pair.two(Heard(before, r), Rest1(before, r), tail3(before, r, all))

def tail0(
  +before: String,
  +r: Head.Read,
  all: Four(before, r)
) -> Rest0(before, r):
  pair.two(Clean(before), Rest0(before, r),
    pair.two(Whole(before, r), Clean(before) & Rest0(before, r),
      tail1(before, r, all)))

def Laws.ahead(before, r, e):
  pair.one(Ahead(before, r), Rest3(before, r), four(before, r, e))

def Laws.old(before, r, e):
  pair.one(Old(before, r), Rest2(before, r),
    pair.two(Ahead(before, r), Rest3(before, r), four(before, r, e)))

def Laws.heard(before, r, after, e):
  pair.one(Heard(before, r), Rest1(before, r),
    tail3(before, r, four(before, r, e)))(after)

def Laws.whole(before, r, at, size, body, left, e):
  pair.one(Whole(before, r), Clean(before) & Rest0(before, r),
    tail1(before, r, four(before, r, e)))(at)(size)(body)(left)

def Laws.unrefused(before, r, e):
  pair.one(Clean(before), Rest0(before, r),
    pair.two(Whole(before, r), Clean(before) & Rest0(before, r),
      tail1(before, r, four(before, r, e))))

def Laws.expects(before, r, e):
  pair.one(Expects(before, r), Chunked(before, r) & Chunks(before, r),
    tail0(before, r, four(before, r, e)))

def Laws.chunked(before, r, e):
  pair.one(Chunked(before, r), Chunks(before, r),
    pair.two(Expects(before, r), Chunked(before, r) & Chunks(before, r),
      tail0(before, r, four(before, r, e))))

def Laws.chunks(before, r, at, size, body, left, e):
  pair.two(Chunked(before, r), Chunks(before, r),
    pair.two(Expects(before, r), Chunked(before, r) & Chunks(before, r),
      tail0(before, r, four(before, r, e))))(at)(size)(body)(left)
