# the state a size line and its CR LF leave: too long, no size, the last chunk,
# or a chunk of the size its text reads as
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./NatOrder.bend as M3
import ./LoopsAreWalks.bend as L
import ./ChunkLineRun.bend as Run
import ./ChunkSizeLine.bend as Size

def sized(zero: Bool, +n: Nat, +len: Nat) -> Line.Scan:
  match zero:
    case True{}:
      Line.scan.going(Nat.is_le(65536n, 2n+len), 2n, 2n+len, 0n)
    case False{}:
      Line.Octets{n}

def judged(well: Bool, +n: Nat, len: Nat) -> Line.Scan:
  match well:
    case False{}:
      Line.BadSize{}
    case True{}:
      sized(Nat.is_eq(n, 0n), n, len)

def held(long: Bool, s: Line.Scan) -> Line.Scan:
  match long:
    case True{}:
      Line.Long{}
    case False{}:
      s

# what the text of a line says it leaves
def verdict(+s: String) -> Line.Scan:
  held(Nat.is_lt(65534n, String.length(s)),
    judged(Http.hex.well(Http.chunks.token(s)), Http.hexlen(s),
      String.length(s)))

# a line's state before its first character
def start() -> Line.Scan:
  Run.open(Line.Lead{}, 0n, 0n, 0n, False{})

law token:
  for +s: String
  {Http.chunks.token(s) == Size.lead(s) : String}

def token(s):
  %Equal.sym(String, Http.upto.loop(s, ';', ""),
    Http.first(String.split(s, ';')), L.upto(s, ';'))
    : {String.trim(_) == Size.lead(s) : String}
  %Equal.sym(String, Http.first(String.split(s, ';')), Size.before_semi(s),
    Size.first_split(s))
    : {String.trim(_) == Size.lead(s) : String}
  Size.trim_end(String.trim_start(Size.before_semi(s)))

law len_go:
  for t: String
  for +p: Line.Phase
  for +n: Nat
  for +d: Nat
  for +len: Nat
  for +o: Bool
  {Run.len.of(Run.chars(t, Run.open(p, n, d, len, o)))
    == Nat.add(len, String.length(t)) : Nat}

def len_go(t, p, n, d, len, o):
  match t:
    case SNil{}:
      Equal.sym(Nat, Nat.add(len, 0n), len, M3.add_zero(len))
    case SCon{+c, +r}:
      +s = Line.scan.char(p, n, d, len, c, o)
      %Equal.sym(Line.Scan, s, Run.step(p, n, d, len, c, o),
        Run.step_is(p, n, d, len, c, o))
        : {Run.len.of(Run.chars(r, _)) == Nat.add(len, 1n+String.length(r))
          : Nat}
      %Equal.sym(Nat, Nat.add(len, 1n+String.length(r)),
        1n+Nat.add(len, String.length(r)),
        M3.add_succ(len, String.length(r)))
        : {Run.len.of(Run.chars(r, Run.step(p, n, d, len, c, o))) == _ : Nat}
      len_go(r, Run.phase.of(s), Run.n.of(s), Run.digits.of(s), 1n+len,
        Bool.or(o, Run.odd.of(s)))

law same:
  for zero: Bool
  for +n: Nat
  for +len: Nat
  {Line.scan.sized(zero, n, len) == sized(zero, n, len) : Line.Scan}

def same(zero, n, len):
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

# what two outcomes that are one say of the parts
law ended:
  for sizeless: Bool
  for +n: Nat
  for +odd: Bool
  for well: Bool
  for +m: Nat
  for +marked: Bool
  for +len: Nat
  for e: {Size.sized(Bool.not(sizeless), n, odd) == Size.sized(well, m, marked)
    : Size.Got}
  {Line.scan.ended(sizeless, n, len) == judged(well, m, len) : Line.Scan}

def got.n(g: Size.Got) -> Nat:
  match g:
    case Size.Ok{n, _odd}:
      n
    case Size.Bad{}:
      0n

def got.ok(g: Size.Got) -> Bool:
  match g:
    case Size.Ok{_n, _odd}:
      True{}
    case Size.Bad{}:
      False{}

def got.odd(g: Size.Got) -> Bool:
  match g:
    case Size.Ok{_n, odd}:
      odd
    case Size.Bad{}:
      False{}

def ended(sizeless, n, odd, well, m, marked, len, e):
  match sizeless well:
    case True{} False{}:
      {==}
    case True{} True{}:
      M1.eq.bit.absurd(&2, {Line.BadSize{} == judged(True{}, m, len)
        : Line.Scan}, Equal.cong(Size.Got, Bool, g => got.ok(g), Size.Bad{},
          Size.Ok{m, marked}, e))
    case False{} False{}:
      M1.eq.bit.absurd(&2, {Line.scan.ended(False{}, n, len)
        == Line.BadSize{} : Line.Scan}, Equal.sym(Bool, True{}, False{},
          Equal.cong(Size.Got, Bool, g => got.ok(g), Size.Ok{n, odd},
            Size.Bad{}, e)))
    case False{} True{}:
      %Equal.cong(Size.Got, Nat, g => got.n(g), Size.Ok{n, odd},
        Size.Ok{m, marked}, e)
        : {Line.scan.sized(Nat.is_eq(n, 0n), n, len) == judged(True{}, _, len)
          : Line.Scan}
      same(Nat.is_eq(n, 0n), n, len)

law within:
  for long: Bool
  for a: Line.Scan
  for b: Line.Scan
  for e: {a == b : Line.Scan}
  {Line.scan.within(long, a) == held(long, b) : Line.Scan}

def within(long, a, b, e):
  match long:
    case True{}:
      {==}
    case False{}:
      e

# what a line leaves, however its outcome says it
law line:
  for +s: String
  {Run.end(Run.chars(s, start())) == verdict(s) : Line.Scan}

def line(s):
  +f = Run.chars(s, start())
  +t = Size.lead(s)
  %Equal.sym(String, Http.chunks.token(s), t, token(s))
    : {Run.end(f) == held(Nat.is_lt(65534n, String.length(s)),
      judged(Http.hex.well(_), Http.hexlen(s), String.length(s))) : Line.Scan}
  %Equal.sym(String, Http.chunks.token(s), t, token(s))
    : {Run.end(f) == held(Nat.is_lt(65534n, String.length(s)),
      judged(Http.hex.well(t), Http.hex.go(_, 0n), String.length(s)))
      : Line.Scan}
  %Equal.sym(Nat, Run.len.of(f), String.length(s),
    len_go(s, Line.Lead{}, 0n, 0n, 0n, False{}))
    : {Line.scan.end(Run.phase.of(f), Run.n.of(f), _)
      == held(Nat.is_lt(65534n, String.length(s)),
        judged(Http.hex.well(t), Http.hex.go(t, 0n), String.length(s)))
      : Line.Scan}
  within(Nat.is_lt(65534n, String.length(s)),
    Line.scan.ended(Line.scan.sizeless(Run.phase.of(f)), Run.n.of(f),
      String.length(s)),
    judged(Http.hex.well(t), Http.hex.go(t, 0n), String.length(s)),
    ended(Line.scan.sizeless(Run.phase.of(f)), Run.n.of(f), Run.odd.of(f),
      Http.hex.well(t), Http.hex.go(t, 0n),
      Bool.not(Size.all(s)), String.length(s),
      Size.whole(s, 0n, False{})))
