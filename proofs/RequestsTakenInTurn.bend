# proofs of laws/RequestsTakenInTurn.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../laws/RequestsTakenInTurn.bend as Laws
import ../laws/defs/WhatFollows.bend as D
import ./JoinedPiecesAreText.bend as J
import ./RequestReadUntilWhole.bend as Whole
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/CutBackTogether.bend as Cut
import ./lemmas/DropNothing.bend as Drop
import ./lemmas/FollowedToTheEnd.bend as Over
import ./lemmas/NatOrder.bend as M3
import ./lemmas/OctetTakeDrop.bend as Take
import ./lemmas/TakenFromFront.bend as Taken
import ./lemmas/WalksOverAppendedText.bend as W

# --- what a connection that goes on says of its request ---

def goes(n: Next.Next) -> Bool:
  match n:
    case Next.Ends{}:
      False{}
    case Next.Goes{old, left}:
      True{}

def old.of(n: Next.Next) -> Bool:
  match n:
    case Next.Ends{}:
      False{}
    case Next.Goes{old, left}:
      old

def left.of(n: Next.Next) -> String:
  match n:
    case Next.Ends{}:
      ""
    case Next.Goes{old, left}:
      left

law ends_not:
  for -P: Data
  for old: Bool
  for left: String
  for e: {Next.Goes{old, left} == Next.Ends{} : Next.Next}
  P

def ends_not(P, old, left, e):
  M1.eq.bit.absurd(&2, P, Equal.sym(Bool, True{}, False{},
    Equal.cong(Next.Next, Bool, n => goes(n), Next.Goes{old, left},
      Next.Ends{}, e)))

law goes_left:
  for +old: Bool
  for +left: String
  for o: Bool
  for m: Maybe<&2, String>
  for e: {Next.Goes{old, left} == Next.next.goes(o, m) : Next.Next}
  {Some{left} == m : Maybe<&2, String>}

def goes_left(old, left, o, m, e):
  match m:
    case None{}:
      ends_not({Some{left} == None{} : Maybe<&2, String>}, old, left, e)
    case Some{+l}:
      Equal.cong(Next.Next, Maybe<&2, String>, n => Some{left.of(n)},
        Next.Goes{old, left}, Next.Goes{o, l}, e)

law goes_old:
  for +old: Bool
  for +left: String
  for +o: Bool
  for m: Maybe<&2, String>
  for e: {Next.Goes{old, left} == Next.next.goes(o, m) : Next.Next}
  {o == old : Bool}

def goes_old(old, left, o, m, e):
  match m:
    case None{}:
      ends_not({o == old : Bool}, old, left, e)
    case Some{+l}:
      Equal.sym(Bool, old, o, Equal.cong(Next.Next, Bool, n => old.of(n),
        Next.Goes{old, left}, Next.Goes{o, l}, e))

law when_ok:
  for +old: Bool
  for +left: String
  for ok: Bool
  for +o: Bool
  for +m: Maybe<&2, String>
  for e: {Next.Goes{old, left} == Next.next.when(ok, o, _u => m) : Next.Next}
  {True{} == ok : Bool}

def when_ok(old, left, ok, o, m, e):
  match ok:
    case False{}:
      ends_not({True{} == False{} : Bool}, old, left, e)
    case True{}:
      {==}

law when_goes:
  for +old: Bool
  for +left: String
  for ok: Bool
  for +o: Bool
  for +m: Maybe<&2, String>
  for e: {Next.Goes{old, left} == Next.next.when(ok, o, _u => m) : Next.Next}
  {Next.Goes{old, left} == Next.next.goes(o, m) : Next.Next}

def when_goes(old, left, ok, o, m, e):
  match ok:
    case False{}:
      ends_not({Next.Goes{old, left} == Next.next.goes(o, m) : Next.Next}, old,
        left, e)
    case True{}:
      e

law of_sound:
  for +old: Bool
  for +left: String
  for bad: Bool
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for e: {Next.Goes{old, left} == Next.next.of(bad, before, ls, after)
    : Next.Next}
  {False{} == bad : Bool}

def of_sound(old, left, bad, before, ls, after, e):
  match bad:
    case True{}:
      ends_not({False{} == True{} : Bool}, old, left, e)
    case False{}:
      {==}

law of_lined:
  for +old: Bool
  for +left: String
  for bad: Bool
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for e: {Next.Goes{old, left} == Next.next.of(bad, before, ls, after)
    : Next.Next}
  {Next.Goes{old, left} == Next.next.lined(before, ls, after) : Next.Next}

def of_lined(old, left, bad, before, ls, after, e):
  match bad:
    case True{}:
      ends_not({Next.Goes{old, left} == Next.next.lined(before, ls, after)
        : Next.Next}, old, left, e)
    case False{}:
      e

# whether a head lets its connection go on
def may(+before: String, +ls: List<&2, String>) -> Bool:
  +version = Http.version.of(Http.first(ls))
  Bool.and(Next.next.asked(version, Http.head.values(Http.head.rest(ls), "connection")),
    Next.next.clear(before))

def is_old(+ls: List<&2, String>) -> Bool:
  String.eq(Http.version.of(Http.first(ls)), "HTTP/1.0")

# what a head's framing fields leave of a text
def rest(+ls: List<&2, String>, +after: String) -> Maybe<&2, String>:
  Next.next.left(Http.head.values(Http.head.rest(ls), "transfer-encoding"),
    Http.head.values(Http.head.rest(ls), "content-length"), Next.next.most(), after)

# --- the request read is the same with another text after it ---

# a head's body has all arrived when what is after it is known
law settled:
  for fault: Maybe<&2, String>
  for +ls: List<&2, String>
  for +s: String
  for +left: String
  for +e: {Some{left} == rest(ls, s) : Maybe<&2, String>}
  {True{} == Step.step.settled(Http.hear.body(Step.step.frame.head(fault, ls),
    s)) : Bool}

def settled(fault, ls, s, left, e):
  match fault:
    case Some{why}:
      {==}
    case None{}:
      Equal.sym(Bool, Step.step.settled(Http.hear.body(Step.step.frame(
        Http.head.coding(Http.head.rest(ls)),
        Http.head.values(Http.head.rest(ls), "content-length")), s)),
        True{}, Over.left_over(
          Http.head.values(Http.head.rest(ls), "transfer-encoding"),
          Http.head.values(Http.head.rest(ls), "content-length"),
          Next.next.most(), s, left, e))

law same_request:
  for +before: String
  for +ls: List<&2, String>
  for +a: String
  for +after: String
  for +left: String
  for +z: String
  for +w: {a ++ left == after : String}
  for +e: {Some{""} == rest(ls, a) : Maybe<&2, String>}
  {Http.ask.lined(before, ls, a ++ z) == Http.ask.lined(before, ls, after)
    : Http.Request}

def same_request(before, ls, a, after, left, z, w, e):
  +fault = Http.head.fault.of(before, ls)
  +done = settled(fault, ls, a, "", e)
  Equal.trans(Http.Request, Http.ask.sound(fault, ls, a ++ z),
    Http.ask.sound(fault, ls, a), Http.ask.sound(fault, ls, after),
    Whole.sound_final(fault, ls, a, z, done),
    Equal.trans(Http.Request, Http.ask.sound(fault, ls, a),
      Http.ask.sound(fault, ls, a ++ left), Http.ask.sound(fault, ls, after),
      Equal.sym(Http.Request, Http.ask.sound(fault, ls, a ++ left),
        Http.ask.sound(fault, ls, a),
        Whole.sound_final(fault, ls, a, left, done)),
      Equal.cong(String, Http.Request, x => Http.ask.sound(fault, ls, x),
        a ++ left, after, w)))

# --- a front is one front ---

law add_comm:
  for a: Nat
  for +b: Nat
  {Nat.add(a, b) == Nat.add(b, a) : Nat}

def add_comm(a, b):
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, M3.add_zero(b))
    case 1n++p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, b), Nat.add(b, p),
          add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), M3.add_succ(b, p)))

# what stands before the end of a text, by their lengths
def front(+s: String, left: String) -> String:
  String.take(s, Nat.sub(String.length(s), String.length(left)))

law front_long:
  for +a: String
  for +left: String
  {Nat.sub(String.length(a ++ left), String.length(left)) == String.length(a)
    : Nat}

def front_long(a, left):
  +n = String.length(a)
  +m = String.length(left)
  Equal.trans(Nat, Nat.sub(String.length(a ++ left), m),
    Nat.sub(Nat.add(m, n), m), n,
    Equal.cong(Nat, Nat, x => Nat.sub(x, m), String.length(a ++ left),
      Nat.add(m, n), Equal.trans(Nat, String.length(a ++ left), Nat.add(n, m),
        Nat.add(m, n), W.len_app(a, left), add_comm(n, m))),
    M3.sub_add(m, n))

law front_is:
  for +a: String
  for +left: String
  for +s: String
  for +w: {a ++ left == s : String}
  {front(s, left) == a : String}

def front_is(a, left, s, w):
  %w : {front(_, left) == a : String}
  Equal.trans(String, front(a ++ left, left),
    String.take(a ++ left, String.length(a)), a,
    Equal.cong(Nat, String, n => String.take(a ++ left, n),
      Nat.sub(String.length(a ++ left), String.length(left)), String.length(a),
      front_long(a, left)), Take.take_prefix(a, left))

# nothing is left of the front alone
law none_left:
  for +ls: List<&2, String>
  for +after: String
  for +left: String
  for t: Taken.Taken(x => rest(ls, x), after, left)
  {Some{""} == rest(ls, front(after, left)) : Maybe<&2, String>}

def none_left(ls, after, left, t):
  (+b, (+w, k)) = t
  Equal.trans(Maybe<&2, String>, Some{""}, rest(ls, b ++ ""),
    rest(ls, front(after, left)),
    Equal.sym(Maybe<&2, String>, rest(ls, b ++ ""), Some{""}, k("")),
    Equal.cong(String, Maybe<&2, String>, x => rest(ls, x), b ++ "",
      front(after, left), Equal.trans(String, b ++ "", b, front(after, left),
        J.app_nil(b), Equal.sym(String, front(after, left), b,
          front_is(b, left, after, w)))))

# --- a request is taken, and nothing else ---

# what comes after a request that was read and whose fields let its connection
# go on, with any text put there
law put:
  for +before: String
  for +ls: List<&2, String>
  for +a: String
  for +after: String
  for +left: String
  for +old: Bool
  for +z: String
  for +w: {a ++ left == after : String}
  for +none: {Some{""} == rest(ls, a) : Maybe<&2, String>}
  for +ez: {rest(ls, a ++ z) == Some{z} : Maybe<&2, String>}
  for +eb: {False{} == Step.step.bad(Http.ask.lined(before, ls, after)) : Bool}
  for +ok: {True{} == may(before, ls) : Bool}
  for +eo: {is_old(ls) == old : Bool}
  {Step.step.asked.of(Http.ask.lined(before, ls, a ++ z), before, ls, a ++ z)
    == Step.Asked{Http.ask.lined(before, ls, after), Next.Goes{old, z}}
    : Step.Heard}

def put(before, ls, a, after, left, old, z, w, none, ez, eb, ok, eo):
  +r = Http.ask.lined(before, ls, after)
  %Equal.sym(Http.Request, Http.ask.lined(before, ls, a ++ z), r,
    same_request(before, ls, a, after, left, z, w, none))
    : {Step.step.asked.of(_, before, ls, a ++ z)
      == Step.Asked{r, Next.Goes{old, z}} : Step.Heard}
  %eb : {Step.Asked{r, Next.next.of(_, before, ls, a ++ z)}
    == Step.Asked{r, Next.Goes{old, z}} : Step.Heard}
  %ok : {Step.Asked{r, Next.next.when(_, is_old(ls), _u => rest(ls, a ++ z))}
    == Step.Asked{r, Next.Goes{old, z}} : Step.Heard}
  %Equal.sym(Maybe<&2, String>, rest(ls, a ++ z), Some{z}, ez)
    : {Step.Asked{r, Next.next.goes(is_old(ls), _)}
      == Step.Asked{r, Next.Goes{old, z}} : Step.Heard}
  Equal.cong(Bool, Step.Heard, o => Step.Asked{r, Next.Goes{o, z}}, is_old(ls),
    old, eo)

# the same as `Laws.taken`, for what stands after the head
def After(
  +before: String,
  +after: String,
  +req: Http.Request,
  +old: Bool,
  +left: String
) -> Type:
  (&a: String -> ({a ++ left == after : String} & (@z: String ->
    {Step.step.asked.cut(Http.Cut{before, a ++ z})
      == Step.Asked{req, Next.Goes{old, z}} : Step.Heard})))

law after_taken.of:
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for +old: Bool
  for +left: String
  for +el: {ls == String.lines(before) : List<&2, String>}
  for +none: {Some{""} == rest(ls, front(after, left)) : Maybe<&2, String>}
  for +eb: {False{} == Step.step.bad(Http.ask.lined(before, ls, after)) : Bool}
  for +ok: {True{} == may(before, ls) : Bool}
  for +eo: {is_old(ls) == old : Bool}
  for t: Taken.Taken(x => rest(ls, x), after, left)
  After(before, after, Http.ask.lined(before, ls, after), old, left)

def after_taken.of(before, ls, after, old, left, el, none, eb, ok, eo, t):
  (+a, (+w, k)) = t
  +none_a = Equal.trans(Maybe<&2, String>, Some{""},
    rest(ls, front(after, left)), rest(ls, a), none,
    Equal.cong(String, Maybe<&2, String>, x => rest(ls, x), front(after, left),
      a, front_is(a, left, after, w)))
  (a, (w, +z => Equal.trans(Step.Heard,
    Step.step.asked.cut(Http.Cut{before, a ++ z}),
    Step.step.asked.of(Http.ask.lined(before, ls, a ++ z), before, ls, a ++ z),
    Step.Asked{Http.ask.lined(before, ls, after), Next.Goes{old, z}},
    Equal.cong(List<&2, String>, Step.Heard,
      x => Step.step.asked.of(Http.ask.lined(before, x, a ++ z), before, x,
        a ++ z), String.lines(before), ls,
      Equal.sym(List<&2, String>, ls, String.lines(before), el)),
    put(before, ls, a, after, left, old, z, w, none_a, k(z), eb, ok, eo))))

law after_taken:
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for +old: Bool
  for +left: String
  for +el: {ls == String.lines(before) : List<&2, String>}
  for +e: {Next.Goes{old, left} == Next.next.of(Step.step.bad(Http.ask.lined(
    before, ls, after)), before, ls, after) : Next.Next}
  After(before, after, Http.ask.lined(before, ls, after), old, left)

def after_taken(before, ls, after, old, left, el, e):
  +bad = Step.step.bad(Http.ask.lined(before, ls, after))
  +el2 = of_lined(old, left, bad, before, ls, after, e)
  +ok = may(before, ls)
  +eg = when_goes(old, left, ok, is_old(ls), rest(ls, after), el2)
  +em = goes_left(old, left, is_old(ls), rest(ls, after), eg)
  +tes = Http.head.values(Http.head.rest(ls), "transfer-encoding")
  +lens = Http.head.values(Http.head.rest(ls), "content-length")
  after_taken.of(before, ls, after, old, left, el,
    none_left(ls, after, left,
      Taken.left_taken(tes, lens, Next.next.most(), after, left, em)),
    of_sound(old, left, bad, before, ls, after, e),
    when_ok(old, left, ok, is_old(ls), rest(ls, after), el2),
    goes_old(old, left, is_old(ls), rest(ls, after), eg),
    Taken.left_taken(tes, lens, Next.next.most(), after, left, em))

# the request read is the one that was heard
law heard_request:
  for +req: Http.Request
  for +old: Bool
  for +left: String
  for +r: Http.Request
  for +n: Next.Next
  for e: {Step.Asked{req, Next.Goes{old, left}} == Step.Asked{r, n}
    : Step.Heard}
  {r == req : Http.Request}

def heard_request(req, old, left, r, n, e):
  Equal.sym(Http.Request, req, r, Equal.cong(Step.Heard, Http.Request,
    h => D.request(h), Step.Asked{req, Next.Goes{old, left}}, Step.Asked{r, n},
    e))

law heard_next:
  for +req: Http.Request
  for +old: Bool
  for +left: String
  for +r: Http.Request
  for +n: Next.Next
  for e: {Step.Asked{req, Next.Goes{old, left}} == Step.Asked{r, n}
    : Step.Heard}
  {Next.Goes{old, left} == n : Next.Next}

def heard_next(req, old, left, r, n, e):
  Equal.cong(Step.Heard, Next.Next, h => D.next(h),
    Step.Asked{req, Next.Goes{old, left}}, Step.Asked{r, n}, e)

# a text is its head, the blank line and what is after it, so it is taken when
# that is
law whole_taken:
  for +raw: String
  for +before: String
  for +after: String
  for +req: Http.Request
  for +r: Http.Request
  for +er: {r == req : Http.Request}
  for +old: Bool
  for +left: String
  for +ec: {Http.Cut{before, after} == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for t: After(Http.head.open(before), after, r, old, left)
  (&t: String -> ({t ++ left == raw : String} & (@z: String ->
    {Step.step.asked(t ++ z) == Step.Asked{req, Next.Goes{old, z}}
      : Step.Heard})))

def whole_taken(raw, before, after, req, r, er, old, left, ec, t):
  (+a, (w, k)) = t
  +crlf = {"\r\n\r\n" : String}
  (before ++ (crlf ++ a), (Equal.trans(String,
    (before ++ (crlf ++ a)) ++ left, before ++ (crlf ++ (a ++ left)), raw,
    J.app_assoc(before, crlf ++ a, left),
    Equal.trans(String, before ++ (crlf ++ (a ++ left)),
      before ++ (crlf ++ after), raw,
      Equal.cong(String, String, x => before ++ (crlf ++ x), a ++ left, after,
        w), Cut.whole(raw, crlf, before, after, ec))),
    +z =>
      %Equal.sym(String, (before ++ (crlf ++ a)) ++ z,
        before ++ (crlf ++ (a ++ z)), J.app_assoc(before, crlf ++ a, z))
        : {Step.step.asked(_) == Step.Asked{req, Next.Goes{old, z}}
          : Step.Heard}
      %Equal.sym(Http.Cut, Http.divide(before ++ (crlf ++ (a ++ z)), crlf),
        Http.Cut{before, a ++ z},
        Cut.again(raw, '\r', "\n\r\n", before, after, a ++ z, ec))
        : {Step.step.asked.cut(Http.ask.open(_)) == Step.Asked{req, Next.Goes{old, z}}
          : Step.Heard}
      %er : {Step.step.asked.cut(Http.Cut{Http.head.open(before), a ++ z})
        == Step.Asked{_, Next.Goes{old, z}} : Step.Heard}
      k(z)))

law taken_at:
  for +raw: String
  for c: Http.Cut
  for +ec: {c == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +req: Http.Request
  for +old: Bool
  for +left: String
  for +e: {Step.Asked{req, Next.Goes{old, left}}
    == Step.step.asked.cut(Http.ask.open(c)) : Step.Heard}
  (&t: String -> ({t ++ left == raw : String} & (@z: String ->
    {Step.step.asked(t ++ z) == Step.Asked{req, Next.Goes{old, z}}
      : Step.Heard})))

def taken_at(raw, c, ec, req, old, left, e):
  match c:
    case Http.NoCut{}:
      Taken.none_some((&t: String -> ({t ++ left == raw : String} & (@z: String
        -> {Step.step.asked(t ++ z) == Step.Asked{req, Next.Goes{old, z}}
          : Step.Heard}))), left,
        ends_not({Some{left} == None{} : Maybe<&2, String>}, old, left,
          heard_next(req, old, left, Http.ask.cut(Http.NoCut{}), Next.Ends{},
            e)))
    case Http.Cut{+before, +after}:
      +head = Http.head.open(before)
      +ls = String.lines(head)
      +r = Http.ask.lined(head, ls, after)
      +n = Next.next.of(Step.step.bad(r), head, ls, after)
      whole_taken(raw, before, after, req, r, heard_request(req, old, left, r,
        n, e), old, left, ec, after_taken(head, ls, after, old, left, {==},
        heard_next(req, old, left, r, n, e)))

def Laws.taken(raw, req, old, left, e):
  taken_at(raw, Http.divide(raw, "\r\n\r\n"), {==}, req, old, left, e)

# --- the request, when it does not go on ---

law asked_at:
  for c: Http.Cut
  {D.request(Step.step.asked.cut(c)) == Http.ask.cut(c) : Http.Request}

def asked_at(c):
  match c:
    case Http.NoCut{}:
      {==}
    case Http.Cut{before, after}:
      {==}

def Laws.asked_request(raw):
  asked_at(Http.ask.open(Http.divide(raw, "\r\n\r\n")))

law whole_at:
  for +raw: String
  for c: Http.Cut
  for +req: Http.Request
  for +old: Bool
  for +left: String
  for +e: {Step.Asked{req, Next.Goes{old, left}} == Step.step.asked.cut(c)
    : Step.Heard}
  {Step.step.wait.done(Step.step.wait.at(raw, c)) == True{} : Bool}

def whole_at(raw, c, req, old, left, e):
  match c:
    case Http.NoCut{}:
      ends_not({False{} == True{} : Bool}, old, left,
        heard_next(req, old, left, Http.ask.cut(Http.NoCut{}), Next.Ends{}, e))
    case Http.Cut{+before, +after}:
      +ls = String.lines(before)
      +r = Http.ask.lined(before, ls, after)
      +bad = Step.step.bad(r)
      +el = of_lined(old, left, bad, before, ls, after,
        heard_next(req, old, left, r, Next.next.of(bad, before, ls, after), e))
      +fault = Http.head.fault.of(before, ls)
      Equal.sym(Bool, True{}, Step.step.settled(Http.hear.body(
        Step.step.frame.head(fault, ls), after)), settled(fault, ls, after,
        left, goes_left(old, left, is_old(ls), rest(ls, after),
          when_goes(old, left, may(before, ls), is_old(ls), rest(ls, after),
            el))))

def Laws.goes_whole(raw, req, old, left, e):
  whole_at(raw, Http.ask.open(Http.divide(raw, "\r\n\r\n")), req, old, left, e)

law bad_at:
  for c: Http.Cut
  for +why: String
  for +e: {Http.Bad{why} == Http.ask.cut(c) : Http.Request}
  {D.next(Step.step.asked.cut(c)) == Next.Ends{} : Next.Next}

def bad_at(c, why, e):
  match c:
    case Http.NoCut{}:
      {==}
    case Http.Cut{+before, +after}:
      +ls = String.lines(before)
      %e : {Next.next.of(Step.step.bad(_), before, ls, after) == Next.Ends{}
        : Next.Next}
      {==}

def Laws.bad_ends(raw, why, e):
  bad_at(Http.ask.open(Http.divide(raw, "\r\n\r\n")), why, e)

# --- where a body ends ---

def Laws.left_unframed(most, after):
  {==}

def Laws.left_coded(most, after):
  {==}

def Laws.left_chunked(body, f):
  {==}

law skip_app:
  for a: String
  for +b: String
  {Next.next.skip(String.length(a), a ++ b) == Some{b} : Maybe<&2, String>}

def skip_app(a, b):
  match a:
    case SNil{}:
      {==}
    case SCon{h, t}:
      skip_app(t, b)

def Laws.left_sized(v, most, body, rest, e):
  %e : {Next.next.length(_, body ++ rest) == Some{rest} : Maybe<&2, String>}
  skip_app(body, rest)

def Laws.left_chunk(size, n, data, after, more, ep, en, ed):
  %ep : {Next.next.size(_, size, data ++ ("\r\n" ++ after), x => more(x))
    == more(after) : Maybe<&2, String>}
  %en : {Next.next.chunk(_, data ++ ("\r\n" ++ after), x => more(x))
    == more(after) : Maybe<&2, String>}
  %Equal.sym(Nat, 1n+n, String.length(data), ed)
    : {Next.next.then(Next.next.then(Next.next.skip(_,
      data ++ ("\r\n" ++ after)), x => Next.next.line(x)), x => more(x))
      == more(after) : Maybe<&2, String>}
  %Equal.sym(Maybe<&2, String>, Next.next.skip(String.length(data),
    data ++ ("\r\n" ++ after)), Some{"\r\n" ++ after},
    skip_app(data, "\r\n" ++ after))
    : {Next.next.then(Next.next.then(_, x => Next.next.line(x)), x => more(x))
      == more(after) : Maybe<&2, String>}
  Equal.cong(String, Maybe<&2, String>, x => more(x), String.drop(after, 0n),
    after, Drop.eq.drop_zero(after))

def Laws.left_last(size, after, more, ep, en):
  %ep : {Next.next.size(_, size, "\r\n" ++ after, x => more(x)) == Some{after}
    : Maybe<&2, String>}
  %en : {Next.next.chunk(_, "\r\n" ++ after, x => more(x)) == Some{after}
    : Maybe<&2, String>}
  Equal.cong(String, Maybe<&2, String>, x => Some{x}, String.drop(after, 0n),
    after, Drop.eq.drop_zero(after))
