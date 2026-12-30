# proofs of laws/ContinueIsSentWhenAsked.bend
import Base
import ../laws/ContinueIsSentWhenAsked.bend as Laws
import ../src/expect.bend as Expect
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/safe.bend as Safe
import ../src/step.bend as Step

# two checks, the second of which fails
law second_fails:
  for +one: Bool
  for +two: Bool
  for e: {two == False{} : Bool}
  {Safe.all.step(one, _u => two) == False{} : Bool}

def second_fails(one, two, e):
  match one:
    case True{}:
      e
    case False{}:
      {==}

def Laws.sent_asked(raw, before, start, fields, waits, lines, version, asks):
  +ls = {String.lines(before) : List<&2, String>}
  +waited = {Step.step.settled(Http.hear.body(Step.step.frame.lined(before, ls),
    "")) : Bool}
  %Equal.sym(Bool, waited, False{}, waits) :
    {Safe.all.step(Bool.not(_), _u => Expect.expect.asked(ls)) == True{} : Bool}
  %Equal.sym(List<&2, String>, ls, start <> fields, lines) :
    {Expect.expect.asked(_) == True{} : Bool}
  %Equal.sym(Bool, String.eq(Http.version.of(start), "HTTP/1.1"), True{},
    version) : {Safe.all.step(_, _u => Next.next.option(
      Http.head.values(fields, "expect"), "100-continue")) == True{} : Bool}
  asks

def Laws.unasked(before, start, fields, after, asks):
  +ls = {start <> fields : List<&2, String>}
  second_fails(Expect.expect.open(before, ls, after), Expect.expect.asked(ls),
    second_fails(String.eq(Http.version.of(start), "HTTP/1.1"),
      Next.next.option(Http.head.values(fields, "expect"), "100-continue"),
      asks))

def Laws.old_unasked(before, start, fields, after, version):
  +ls = {start <> fields : List<&2, String>}
  second_fails(Expect.expect.open(before, ls, after), Expect.expect.asked(ls),
    Equal.cong(Bool, Bool, xx => Safe.all.step(xx, _u => Next.next.option(
      Http.head.values(fields, "expect"), "100-continue")),
      String.eq(Http.version.of(start), "HTTP/1.1"), False{}, version))

def Laws.settled_unsent(raw, before, after, done):
  +ls = {String.lines(before) : List<&2, String>}
  +over = {Step.step.settled(Http.hear.body(Step.step.frame.lined(before, ls),
    after)) : Bool}
  Equal.cong(Bool, Bool, xx => Safe.all.step(xx, _u => Expect.expect.asked(ls)),
    Expect.expect.open(before, ls, after), False{},
    second_fails(String.is_empty(after), Bool.not(over),
      Equal.cong(Bool, Bool, xx => Bool.not(xx), over, True{}, done)))

def Laws.begun_unsent(before, ls, h, t):
  {==}

def Laws.split_same(a, b):
  {==}

def Laws.sent_once(h, b):
  {==}

# a number is itself
law same_nat:
  for +n: Nat
  {Nat.is_eq(n, n) == True{} : Bool}

def same_nat(n):
  match n:
    case 0n:
      {==}
    case 1n+m:
      same_nat(m)

def Laws.held_same(before, at, size):
  +ls = {String.lines(before) : List<&2, String>}
  Equal.cong(Bool, Bool,
    xx => Safe.all.step(xx, _u => Expect.expect.head(before, ls, "")),
    Nat.is_eq(U32.to_nat(at), U32.to_nat(at)), True{}, same_nat(U32.to_nat(at)))

def Laws.held_begun(before, ls, at, size, have, more):
  Equal.cong(Bool, Bool,
    xx => Safe.all.step(xx, _u => Expect.expect.head(before, ls, "")),
    Nat.is_eq(have, U32.to_nat(at)), False{}, more)

def Laws.reply_skipped(f, head, h, t):
  {==}
