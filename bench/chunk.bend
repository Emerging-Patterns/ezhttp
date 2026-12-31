# Differential check for what src/chunkscan.bend trusts: fed the octets of a
# chunked body cut anywhere, its walk keeps the state of Line.scan.text, the
# data of Line.scan.data, the count of Line.scan.walked and `plain` as
# Line.scan.unmarked, and stops after the octet that stopped it. The bodies
# are random, from a fixed seed; the flake check fails on any DIFF line.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/chunkline.bend as Line
import ../src/chunkscan.bend as Chunk

# the next of a xorshift generator
def rand.next(+x: U32) -> U32:
  +a = U32.xor(x, U32.shln(x, 13n))
  +b = U32.xor(a, U32.shrn(a, 17n))
  U32.xor(b, U32.shln(b, 5n))

# the one at `i` of a list of texts, "" past its end
def pick(i: Nat, xs: List<&2, String>) -> String:
  match i xs:
    case 0n Nil{}:
      ""
    case 0n Con{x, _t}:
      x
    case 1n+_n Nil{}:
      ""
    case 1n+n Con{_x, t}:
      pick(n, t)

# a number below `n` from a generator's state
def below(x: U32, n: U32) -> Nat:
  U32.to_nat(U32.mod(x, n))

# octets that data and junk are made of
def octets() -> List<&2, String>:
  ["a", "b", "\r", "\n", ";", "0", " ", "\t", "\u{0}", "\u{FF}", "f", "5"]

# `n` random octets
def junk(n: Nat, +x: U32, tail: String) -> String:
  match n:
    case 0n:
      tail
    case 1n+m:
      pick(below(x, 12), octets()) ++ junk(m, rand.next(x), tail)

# size lines' tokens: small ones, decorated ones, and sizes at and past what
# a U32 holds
def sizes() -> List<&2, String>:
  ["1", "2", "3", "5", "a", "10", "1f", "001", " 4", "4 ", "4\t", "3;x",
   "3;a=\"b\"", "2;\ry", "", " ", "-1", "0x2", "g", "1 1", "ffffffff",
   "100000000", "100000005", "fffffffffff", "100000000000", "00000000001"]

# the octets a token asks for, for the small ones
def asked() -> List<&2, U32>:
  [1, 2, 3, 5, 10, 16, 31, 1, 4, 4, 4, 3, 3, 2]

# the number at `i`, or `other` past the end
def nth(i: Nat, xs: List<&2, U32>, other: U32) -> U32:
  match i xs:
    case 0n Nil{}:
      other
    case 0n Con{x, _t}:
      x
    case 1n+_n Nil{}:
      other
    case 1n+n Con{_x, t}:
      nth(n, t, other)

# what may stand where a chunk's CR LF should
def closes() -> List<&2, String>:
  ["\r\n", "\r\n", "\r\n", "\r\n", "\r\n", "\r\n", "\r\n", "\r\n", "X",
   "\rX", "", "\n", "\r"]

# what may follow the chunks
def lasts() -> List<&2, String>:
  ["0\r\n\r\n", "0\r\n\r\n", "000\r\n\r\n", "0;q\r\n\r\n", "0 \r\n\r\n",
   "0\r\nX: 1\r\n\r\n", "0\r\nX: 1\r\nY: 2\r\n\r\n", "0\r\n\rx\r\n\r\n",
   "0\r\na\n\r\n\r\n", "0\r\n", "0\r", "0", "", "0\r\n\r\nGET / ",
   "0\r\nX: 1\r\n"]

# the chunks of a body, then what ends it
def chunks(n: Nat, +x: U32) -> String:
  match n:
    case 0n:
      pick(below(x, 15), lasts())
    case 1n+m:
      +y = rand.next(x)
      +z = rand.next(y)
      +i = below(y, 26)
      pick(i, sizes()) ++ "\r\n" ++ junk(U32.to_nat(nth(i, asked(), U32.mod(z, 40))),
        z, pick(below(rand.next(z), 13), closes()) ++ chunks(m, rand.next(rand.next(z))))

# `n` of one text
def rep(n: Nat, +x: String, tail: String) -> String:
  match n:
    case 0n:
      tail
    case 1n+m:
      rep(m, x, x ++ tail)

# a size line or a trailer section of `n` octets and a few
def long.of(line: Bool, n: Nat) -> String:
  match line:
    case True{}:
      "3;" ++ rep(n, "e", "\r\nabc\r\n0\r\n\r\n")
    case False{}:
      "1\r\na\r\n0\r\nT: " ++ rep(n, "t", "\r\n\r\n")

# the same around the limit on a line
def long(+x: U32) -> String:
  long.of(U32.is_eq(U32.mod(rand.next(x), 2), 0),
    Nat.add(65522n, below(x, 24)))

# junk to stand in front of a body, when it gets any
def front.of(spoil: Bool, +y: U32) -> String:
  match spoil:
    case True{}:
      junk(below(rand.next(y), 4), y, "")
    case False{}:
      ""

# a body of random chunks, now and then with junk in front of it
def short(+x: U32) -> String:
  +y = rand.next(x)
  +front = front.of(U32.is_eq(U32.mod(y, 8), 0), y)
  front ++ chunks(below(rand.next(rand.next(y)), 6), rand.next(y))

# one in 200 has a long line, the rest are random chunks
def body.of(long.one: Bool, +x: U32) -> String:
  match long.one:
    case True{}:
      long(x)
    case False{}:
      short(x)

# a body
def body(+x: U32) -> String:
  body.of(U32.is_eq(U32.mod(x, 200), 0), rand.next(x))

# the octets of a text written into a buffer from `at` on
def write(t: String, b: Bytes.Bytes, +at: U32) -> Bytes.Bytes:
  match t:
    case SNil{}:
      b
    case SCon{c, rest}:
      write(rest, Bytes.set(b, at, Char.to_u32(c)), (at + 1 : U32))

# a text's octets as a buffer
def buffer(+t: String) -> Bytes.Bytes:
  write(t, Bytes.new(U32.from_nat(String.length(t))), 0)

# whether the octets of a buffer from `at` on are those of a text
def same.octet(
  c: Char,
  r: Bytes.Bytes & Maybe<&2, U32>,
  next: Bytes.Bytes -> Bool
) -> Bool:
  (b, got) = r
  match got:
    case None{}:
      False{}
    case Some{v}:
      Bool.and(U32.is_eq(v, Char.to_u32(c)), next(b))

# the same, along the text
def same.at(t: String, b: Bytes.Bytes, +at: U32) -> Bool:
  match t:
    case SNil{}:
      True{}
    case SCon{c, rest}:
      same.octet(c, Bytes.get(b, at), b2 => same.at(rest, b2, (at + 1 : U32)))

# whether a buffer is a text's octets and no more
def same(+t: String, r: Bytes.Bytes & U32) -> Bool:
  (b, n) = r
  Bool.and(U32.is_eq(n, U32.from_nat(String.length(t))), same.at(t, b, 0))

# a state, shown
def show(s: Line.Scan) -> String:
  match s:
    case Line.Size{_p, n, _d, len, _c, _o}:
      "size " ++ Nat.show(n) ++ " " ++ Nat.show(len)
    case Line.Octets{left}:
      "octets " ++ Nat.show(left)
    case Line.DataCr{}:
      "data-cr"
    case Line.DataLf{}:
      "data-lf"
    case Line.Torn{}:
      "torn"
    case Line.Trail{m, t, r}:
      "trail " ++ Nat.show(m) ++ " " ++ Nat.show(t) ++ " " ++ Nat.show(r)
    case Line.Finished{_c}:
      "finished"
    case Line.BadSize{}:
      "bad-size"
    case Line.Long{}:
      "long"
    case Line.Short{}:
      "short"

# the walk after its last piece against the text's; where it stopped is
# `front` octets and the body's, less those the earlier pieces held
def judge(+t: String, f: Chunk.Feed, +front: Nat, +before: Nat) -> String:
  Chunk.Feed{+s, out, +walked, plain, +stop} = f
  +want = Line.scan.text(t, Line.scan.start())
  +count = Line.scan.walked(t, Line.scan.start())
  +state = String.eq(show(s), show(want))
  +data = same(Line.scan.data(t, Line.scan.start()), Bytes.length(out))
  +counted = U32.is_eq(walked, U32.from_nat(count))
  +marks = Bool.not(Bool.xor(plain, Line.scan.unmarked(t, Line.scan.start())))
  +ends = Bool.or(Bool.not(Line.scan.stops(want)),
    U32.is_eq(stop, U32.from_nat(Nat.sub(Nat.add(front, count), before))))
  Bool.pick(String,
    Bool.and(state, Bool.and(data, Bool.and(counted, Bool.and(marks, ends)))),
    "", "DIFF walk=" ++ show(s) ++ " text=" ++ show(want) ++ " walked="
      ++ U32.show(walked) ++ " of " ++ Nat.show(count) ++ " data="
      ++ Bool.pick(String, data, "same", "other") ++ " on "
      ++ Nat.show(String.length(t)) ++ " octets: " ++ String.take(t, 40n))

# the walk, and whether it has stopped
def stopped(f: Chunk.Feed) -> Chunk.Feed & Bool:
  Chunk.Feed{+s, out, walked, plain, stop} = f
  (Chunk.Feed{s, out, walked, plain, stop}, Line.scan.stops(s))

# the walk after a piece, the piece's buffer dropped
def fed(r: Chunk.Feed & Bytes.Bytes) -> Chunk.Feed & Bool:
  (f, _piece) = r
  stopped(f)

# judged once nothing more is fed, as the server does: the walk has stopped or
# the body has no more
def turn(
  done: Bool,
  +t: String,
  f: Chunk.Feed,
  +front: Nat,
  +before: Nat,
  more: Chunk.Feed -> String
) -> String:
  match done:
    case True{}:
      judge(t, f, front, before)
    case False{}:
      more(f)

# the same of the walk and whether it has stopped
def after(
  r: Chunk.Feed & Bool,
  last: Bool,
  t: String,
  front: Nat,
  before: Nat,
  more: Chunk.Feed -> String
) -> String:
  (f, stop) = r
  turn(Bool.or(stop, last), t, f, front, before, more)

# feed `rest` of the body `t` in pieces of random lengths. `front` octets
# stand before the body in the first piece; `before` counts the body's octets
# in earlier pieces
def feed(
  fuel: Nat,
  +t: String,
  +rest: String,
  +x: U32,
  +front: Nat,
  +before: Nat,
  f: Chunk.Feed
) -> String:
  match fuel:
    case 0n:
      "DIFF the pieces ran out"
    case 1n+n:
      +wide = Nat.is_lt(2000n, String.length(rest))
      +most = Bool.pick(U32, wide, 40000,
        Bool.pick(U32, U32.is_eq(U32.mod(x, 3), 0), 3, 70))
      +len = Nat.add(below(rand.next(x), most), 1n)
      +left = String.drop(rest, len)
      +piece = junk(front, x, String.take(rest, len))
      after(fed(Chunk.feed(f, buffer(piece), U32.from_nat(front))),
        String.is_empty(left), t, front, before,
        f2 => feed(n, t, left, rand.next(x), 0n,
          Nat.add(before, String.length(String.take(rest, len))), f2))

# one body, from a seed
def one(+x: U32) -> String:
  +t = body(x)
  +y = rand.next(rand.next(x))
  feed(Nat.add(String.length(t), 1n), t, t, rand.next(y), below(y, 4), 0n,
    Chunk.Feed{Line.scan.start(), Bytes.new(0), 0, True{}, 0})

# a body's line before those of the ones before it, when it has one
def differs(
  none: Bool,
  line: String,
  x: U32,
  bad: List<&2, String>
) -> List<&2, String>:
  match none:
    case True{}:
      bad
    case False{}:
      (line ++ " (seed " ++ U32.show(x) ++ ")") <> bad

# the same, asked of the line
def kept(+line: String, x: U32, bad: List<&2, String>) -> List<&2, String>:
  differs(String.is_empty(line), line, x, bad)

# `n` bodies: the lines of those that differ, and how many ran
def cases(n: Nat, +x: U32, +ran: U32, bad: List<&2, String>) -> String:
  match n:
    case 0n:
      String.join(List.reverse(&2, String, ("cases " ++ U32.show(ran)) <> bad),
        "\n")
    case 1n+m:
      cases(m, rand.next(rand.next(rand.next(x))), (ran + 1 : U32),
        kept(one(x), x, bad))

# run them all
def main() -> IO(Unit):
  IO.print(cases(6000n, 2463534242, 0, []))
