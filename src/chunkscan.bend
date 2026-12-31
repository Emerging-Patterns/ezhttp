# ezhttp/src/chunkscan: a chunked body read off its packed octets, a piece at
# a time, keeping only where it stands and the data read; no body is made text.
# Trusted, not proved: that over the octets of the pieces it keeps the state of
# Line.scan.text, the data of Line.scan.data, the count of Line.scan.walked,
# `plain` as Line.scan.unmarked, and stops after the octet that stopped it. It
# copies a chunk's data in one slice where those take it an octet at a time.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./chunkline.bend as Line

# where the body stands, the data read, the octets of the body walked, whether
# no size line had a blank or an extension, and where in the last piece it
# stopped
type Feed is Type:  # noqa: L001 it holds Bytes, which no law reaches (trusted above)
  Feed{scan: Line.Scan, out: Bytes.Bytes, walked: U32, plain: Bool, stop: U32}

# a walk in hand: as Feed, with the piece and where the walk is in it
type Walk is Type:  # noqa: L001 it holds Bytes, which no law reaches (trusted above)
  Walk{scan: Line.Scan, piece: Bytes.Bytes, out: Bytes.Bytes, at: U32, walked: U32,
    plain: Bool}

# data of the chunk, as much of it as this piece has
def walk.data(
  +left: Nat,
  r: Bytes.Bytes & Bytes.Bytes,
  out: Bytes.Bytes,
  +at: U32,
  +walked: U32,
  plain: Bool,
  +k: U32
) -> Walk:
  (piece, part) = r
  +took = U32.to_nat(k)
  Walk{Line.scan.after.data(Nat.is_eq(left, took), Nat.sub(left, took)), piece,
    Bytes.append(out, part), (at + k : U32), (walked + k : U32), plain}

def walk.marked(
  +s: Line.Scan,
  piece: Bytes.Bytes,
  out: Bytes.Bytes,
  at: U32,
  walked: U32,
  plain: Bool
) -> Walk:
  Walk{s, piece, out, at, walked, Bool.and(plain, Bool.not(Line.scan.marked(s)))}

def walk.octet(
  s: Line.Scan,
  len: U32,
  r: Array<U32> & U32,
  out: Bytes.Bytes,
  +at: U32,
  +walked: U32,
  plain: Bool
) -> Walk:
  (words, c) = r
  walk.marked(Line.scan.octet(s, Chr{c}), Bytes.Bytes{len, words}, out, (at + 1 : U32),
    (walked + 1 : U32), plain)

def walk.step(w: Walk, +len: U32) -> Walk:
  Walk{s, piece, out, +at, +walked, plain} = w
  match s:
    case Line.Octets{+left}:
      # as Nats first: a chunk can say 2^32 octets and more, which a U32
      # would wrap
      +k = U32.from_nat(Nat.min(left, U32.to_nat((len - at : U32))))
      walk.data(left, Bytes.slice(piece, at, k), out, at, walked, plain, k)
    case other:
      Bytes.Bytes{n, words} = piece
      walk.octet(other, n, Bytes.peek(words, at), out, at, walked, plain)

def walk.unless(
  stop: Bool,
  w: Walk,
  +len: U32,
  rest: Walk -> Walk
) -> Walk:
  match stop:
    case True{}:
      w
    case False{}:
      rest(walk.step(w, len))

def walk.check(w: Walk, +len: U32, rest: Walk -> Walk) -> Walk:
  Walk{+s, piece, out, +at, walked, plain} = w
  walk.unless(Bool.or(Line.scan.stops(s), U32.is_ge(at, len)),
    Walk{s, piece, out, at, walked, plain}, len, rest)

def walk.go(fuel: Nat, w: Walk, +len: U32) -> Walk:
  match fuel:
    case 0n:
      w
    case 1n+f:
      walk.check(w, len, w2 => walk.go(f, w2, len))

def feed.end(w: Walk) -> Feed & Bytes.Bytes:
  Walk{s, piece, out, at, walked, plain} = w
  (Feed{s, out, walked, plain, at}, piece)

def feed.of(f: Feed, +from: U32, r: Bytes.Bytes & U32) -> Feed & Bytes.Bytes:
  Feed{s, out, walked, plain, _stop} = f
  (piece, +len) = r
  feed.end(walk.go(U32.to_nat(len), Walk{s, piece, out, from, walked, plain},
    len))

# the octets of a piece from `from` on, walked; the piece back
def feed(f: Feed, piece: Bytes.Bytes, +from: U32) -> Feed & Bytes.Bytes:  # noqa: L001 walks Bytes (trusted above)
  feed.of(f, from, Bytes.length(piece))
