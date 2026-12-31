# ezhttp/src/chunkline: where a chunked body stands after an octet more, for
# every state it can stand in (RFC 9112 §7.1). Pure, so that laws reach it:
# src/chunkscan.bend runs it over the packed octets.
import Base

# in a size line: the blanks before the size, its leading zeros, its other
# digits, the blanks after it, an extension, or a line that is no size
type Phase is Data:
  Lead{}
  Zeros{}
  Digits{}
  After{}
  Extension{}
  NoSize{}

# `n` is the size so far, `digits` how many digits it has after its leading
# zeros, `len` the octets of the line, a CR not yet followed (`cr`) not
# counted; `odd` whether the line has held more than hex digits
type Scan is Data:
  Size{phase: Phase, n: Nat, digits: Nat, len: Nat, cr: Bool, odd: Bool}
  Octets{left: Nat}
  DataCr{}
  DataLf{}
  Torn{}
  Trail{matched: Nat, total: Nat, run: Nat}
  Finished{clean: Bool}
  BadSize{}
  Long{}
  Short{}

def scan.start() -> Scan:
  Size{Lead{}, 0n, 0n, 0n, False{}, False{}}

def scan.blank(c: Char) -> Bool:
  Char.is_space(c)

def scan.hex.of(+c: U32) -> U32:
  Bool.pick(U32, Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57)),
    (c - 48 : U32),
    Bool.pick(U32, Bool.and(U32.is_ge(c, 97), U32.is_le(c, 102)),
      (c - 87 : U32),
      Bool.pick(U32, Bool.and(U32.is_ge(c, 65), U32.is_le(c, 70)),
        (c - 55 : U32), 16)))

def scan.pick(c: Bool, a: Scan, b: Scan) -> Scan:
  Bool.pick(Scan, c, a, b)

def scan.line(phase: Phase, n: Nat, digits: Nat, len: Nat, odd: Bool) -> Scan:
  Size{phase, n, digits, len, False{}, odd}

# a hex digit of the size, when it may have one more
def scan.digit(
  fits: Bool,
  n: Nat,
  digits: Nat,
  len: Nat,
  v: U32,
  odd: Bool
) -> Scan:
  match fits:
    case True{}:
      scan.line(Digits{}, Nat.add(Nat.mul(n, 16n), U32.to_nat(v)),
        1n+digits, len, odd)
    case False{}:
      scan.line(NoSize{}, n, digits, len, True{})

# a leading zero stays one; any other digit is one of the size's
def scan.zero(
  zero: Bool,
  n: Nat,
  digits: Nat,
  len: Nat,
  v: U32,
  odd: Bool
) -> Scan:
  match zero:
    case True{}:
      scan.line(Zeros{}, n, digits, len, odd)
    case False{}:
      scan.digit(True{}, n, digits, len, v, odd)

# an octet that is no blank and no `;`, before the size or in it
def scan.in(
  hex: Bool,
  +phase: Phase,
  size: Nat,
  +digits: Nat,
  len: Nat,
  +v: U32,
  zero: Bool,
  odd: Bool
) -> Scan:
  match hex:
    case False{}:
      scan.line(NoSize{}, size, digits, len, True{})
    case True{}:
      match phase:
        case Lead{}:
          scan.zero(zero, size, digits, len, v, odd)
        case Zeros{}:
          scan.zero(zero, size, digits, len, v, odd)
        case Digits{}:
          scan.digit(Nat.is_lt(digits, 11n), size, digits, len, v, odd)
        case After{}:
          scan.line(NoSize{}, size, digits, len, True{})
        case Extension{}:
          scan.line(Extension{}, size, digits, len, True{})
        case NoSize{}:
          scan.line(NoSize{}, size, digits, len, True{})

def scan.after.blank(phase: Phase) -> Phase:
  match phase:
    case Lead{}:
      Lead{}
    case Zeros{}:
      After{}
    case Digits{}:
      After{}
    case After{}:
      After{}
    case Extension{}:
      Extension{}
    case NoSize{}:
      NoSize{}

def scan.after.semi(phase: Phase) -> Phase:
  match phase:
    case Lead{}:
      NoSize{}
    case Zeros{}:
      Extension{}
    case Digits{}:
      Extension{}
    case After{}:
      Extension{}
    case Extension{}:
      Extension{}
    case NoSize{}:
      NoSize{}

def scan.over(phase: Phase) -> Bool:
  match phase:
    case Extension{}:
      True{}
    case NoSize{}:
      True{}
    case _:
      False{}

def scan.other(
  semi: Bool,
  phase: Phase,
  n: Nat,
  digits: Nat,
  len: Nat,
  c: Char,
  odd: Bool
) -> Scan:
  match semi:
    case True{}:
      scan.line(scan.after.semi(phase), n, digits, len, True{})
    case False{}:
      +x = c
      +v = scan.hex.of(Char.to_u32(x))
      scan.in(U32.is_lt(v, 16), phase, n, digits, len, v, Char.is_eq(x, '0'),
        odd)

def scan.spaced(
  blank: Bool,
  phase: Phase,
  n: Nat,
  digits: Nat,
  len: Nat,
  +c: Char,
  odd: Bool
) -> Scan:
  match blank:
    case True{}:
      scan.line(scan.after.blank(phase), n, digits, len, True{})
    case False{}:
      scan.other(Char.is_eq(c, ';'), phase, n, digits, len, c, odd)

def scan.open(
  over: Bool,
  phase: Phase,
  n: Nat,
  digits: Nat,
  len: Nat,
  +c: Char,
  odd: Bool
) -> Scan:
  match over:
    case True{}:
      scan.line(phase, n, digits, len, True{})
    case False{}:
      scan.spaced(scan.blank(c), phase, n, digits, len, c, odd)

# an octet of a size line that ends nothing
def scan.char(
  +phase: Phase,
  n: Nat,
  digits: Nat,
  len: Nat,
  c: Char,
  odd: Bool
) -> Scan:
  scan.open(scan.over(phase), phase, n, digits, 1n+len, c, odd)

# the same, unless the line is then too long to end
def scan.within(long: Bool, s: Scan) -> Scan:
  match long:
    case True{}:
      Long{}
    case False{}:
      s

def scan.more(
  phase: Phase,
  n: Nat,
  digits: Nat,
  +len: Nat,
  c: Char,
  odd: Bool
) -> Scan:
  scan.within(Nat.is_le(65536n, 1n+len),
    scan.char(phase, n, digits, len, c, odd))

# a CR not yet followed, held
def scan.held(phase: Phase, n: Nat, digits: Nat, +len: Nat, odd: Bool) -> Scan:
  scan.within(Nat.is_le(65536n, 1n+len),
    Size{phase, n, digits, len, True{}, odd})

# a trailer section with `total` octets so far, `long` when that is the limit;
# the last chunk's line and its CR LF may be there already
def scan.going(long: Bool, next: Nat, total: Nat, run: Nat) -> Scan:
  match long:
    case True{}:
      Long{}
    case False{}:
      Trail{next, total, run}

def scan.sized(zero: Bool, +n: Nat, +len: Nat) -> Scan:
  match zero:
    case True{}:
      scan.going(Nat.is_le(65536n, 2n+len), 2n, 2n+len, 0n)
    case False{}:
      Octets{n}

def scan.ended(bad: Bool, +n: Nat, len: Nat) -> Scan:
  match bad:
    case True{}:
      BadSize{}
    case False{}:
      scan.sized(Nat.is_eq(n, 0n), n, len)

def scan.sizeless(phase: Phase) -> Bool:
  match phase:
    case Lead{}:
      True{}
    case NoSize{}:
      True{}
    case _:
      False{}

# the size line's CR LF
def scan.end(phase: Phase, n: Nat, +len: Nat) -> Scan:
  scan.within(Nat.is_lt(65534n, len),
    scan.ended(scan.sizeless(phase), n, len))

# an octet that is not the LF of a held CR: a CR is held, any other is the
# line's
def scan.plain(
  cr: Bool,
  phase: Phase,
  n: Nat,
  digits: Nat,
  len: Nat,
  c: Char,
  odd: Bool
) -> Scan:
  match cr:
    case True{}:
      scan.held(phase, n, digits, len, odd)
    case False{}:
      scan.more(phase, n, digits, len, c, odd)

# the octet `c` after a CR that no LF followed: the CR was of the line
def scan.after.cr(s: Scan, +c: Char) -> Scan:
  match s:
    case Size{phase, n, digits, len, _cr, odd}:
      scan.plain(Char.is_eq(c, '\r'), phase, n, digits, len, c, odd)
    case other:
      other

def scan.followed(
  lf: Bool,
  +phase: Phase,
  +n: Nat,
  +digits: Nat,
  +len: Nat,
  c: Char,
  +odd: Bool
) -> Scan:
  match lf:
    case True{}:
      scan.end(phase, n, len)
    case False{}:
      scan.after.cr(scan.more(phase, n, digits, len, '\r', odd), c)

def scan.size(
  cr: Bool,
  phase: Phase,
  n: Nat,
  digits: Nat,
  len: Nat,
  +c: Char,
  odd: Bool
) -> Scan:
  match cr:
    case False{}:
      scan.plain(Char.is_eq(c, '\r'), phase, n, digits, len, c, odd)
    case True{}:
      scan.followed(Char.is_eq(c, '\n'), phase, n, digits, len, c, odd)

# --- the trailer section: to the first CR LF CR LF, the size line's CR LF
# counted; `total` is the octets from the last size line on ---

def scan.want(matched: Nat) -> Char:
  match matched:
    case 0n:
      '\r'
    case 1n+0n:
      '\n'
    case 2n+0n:
      '\r'
    case 3n+_more:
      '\n'

def scan.again(cr: Bool) -> Nat:
  match cr:
    case True{}:
      1n
    case False{}:
      0n

def scan.next(hit: Bool, matched: Nat, c: Char) -> Nat:
  match hit:
    case True{}:
      1n+matched
    case False{}:
      scan.again(Char.is_eq(c, '\r'))

def scan.done(done: Bool, +next: Nat, +total: Nat, +run: Nat) -> Scan:
  match done:
    case True{}:
      scan.within(Nat.is_lt(65536n, total), Finished{Nat.is_eq(run, 1n)})
    case False{}:
      scan.going(Nat.is_le(65536n, total), next, total, 1n+run)

def scan.trail.at(+next: Nat, total: Nat, run: Nat) -> Scan:
  scan.done(Nat.is_eq(next, 4n), next, 1n+total, run)

def scan.trail(+matched: Nat, total: Nat, run: Nat, +c: Char) -> Scan:
  scan.trail.at(scan.next(Char.is_eq(c, scan.want(matched)), matched, c),
    total, run)

def scan.cr(cr: Bool) -> Scan:
  scan.pick(cr, DataLf{}, Torn{})

def scan.lf(lf: Bool) -> Scan:
  scan.pick(lf, scan.start(), Short{})

def scan.after.data(last: Bool, left: Nat) -> Scan:
  match last:
    case True{}:
      DataCr{}
    case False{}:
      Octets{left}

# the state after one more octet
def scan.octet(s: Scan, +c: Char) -> Scan:
  match s:
    case Size{phase, n, digits, len, cr, odd}:
      scan.size(cr, phase, n, digits, len, c, odd)
    case Octets{left}:
      match left:
        case 0n:
          scan.cr(Char.is_eq(c, '\r'))
        case 1n+ +more:
          scan.after.data(Nat.is_eq(more, 0n), more)
    case DataCr{}:
      scan.cr(Char.is_eq(c, '\r'))
    case DataLf{}:
      scan.lf(Char.is_eq(c, '\n'))
    case Torn{}:
      Short{}
    case Trail{matched, total, run}:
      scan.trail(matched, total, run, c)
    case Finished{clean}:
      Finished{clean}
    case BadSize{}:
      BadSize{}
    case Long{}:
      Long{}
    case Short{}:
      Short{}

# the state after a text of octets
def scan.text(t: String, s: Scan) -> Scan:
  match t:
    case SNil{}:
      s
    case SCon{c, rest}:
      scan.text(rest, scan.octet(s, c))

def scan.stops(s: Scan) -> Bool:
  match s:
    case Finished{_clean}:
      True{}
    case BadSize{}:
      True{}
    case Long{}:
      True{}
    case Short{}:
      True{}
    case _:
      False{}

def scan.marked(s: Scan) -> Bool:
  match s:
    case Size{_phase, _n, _digits, _len, _cr, odd}:
      odd
    case _:
      False{}

# --- what a run over a text of octets leaves besides the state ---

# an octet in front of the data, when the state takes it as a chunk's
def scan.keeps(s: Scan, c: Char, rest: String) -> String:
  match s:
    case Octets{left}:
      match left:
        case 0n:
          rest
        case 1n+_more:
          SCon{c, rest}
    case _:
      rest

# the data of the chunks in a text, from the state `s` on
def scan.data(t: String, +s: Scan) -> String:
  match t:
    case SNil{}:
      SNil{}
    case SCon{+c, rest}:
      scan.keeps(s, c, scan.data(rest, scan.octet(s, c)))

# the octets walked before the machine stops
def scan.walk.on(stop: Bool, more: Unit -> Nat) -> Nat:
  match stop:
    case True{}:
      0n
    case False{}:
      more(Unit{})

# how many octets of a text are walked, from the state `s` on
def scan.walked(t: String, +s: Scan) -> Nat:
  match t:
    case SNil{}:
      0n
    case SCon{c, rest}:
      scan.walk.on(scan.stops(s), _u => 1n+scan.walked(rest, scan.octet(s, c)))

# whether no state on the way had a blank or an extension in its size line
def scan.unmarked(t: String, s: Scan) -> Bool:
  match t:
    case SNil{}:
      True{}
    case SCon{c, rest}:
      +next = scan.octet(s, c)
      Bool.and(Bool.not(scan.marked(next)), scan.unmarked(rest, next))
