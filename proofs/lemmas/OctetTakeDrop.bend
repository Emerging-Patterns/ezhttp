# octets taken and dropped are String.take and String.drop
import Base
import ../../src/http.bend as Http
import ../../laws/OneOctetPerChar.bend as L1
import ./BaseEqualities.bend as M1
import ./OctetLength.bend as Len

# --- octets after a prefix ---

# the first |b| characters of b ++ r are b
def take_prefix(
  b: String,
  r: String
) -> {String.take(String.append(b, r), String.length(b)) == b : String}:
  match b:
    case SNil{}:
      match r:
        case SNil{}:
          {==}
        case SCon{h, t}:
          {==}
    case SCon{h, t}:
      Equal.cong(String, String, x => SCon{h, x},
        String.take(String.append(t, r), String.length(t)), t,
        take_prefix(t, r))

# all of a text's characters are the text
law take_whole:
  for s: String
  {String.take(s, String.length(s)) == s : String}

def take_whole(s):
  match s:
    case SNil{}:
      {==}
    case SCon{h, +t}:
      Equal.cong(String, String, x => SCon{h, x},
        String.take(t, String.length(t)), t, take_whole(t))

# no characters of a text are none
law take_none:
  for b: String
  {String.take(b, 0n) == "" : String}

def take_none(b):
  match b:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

# the first characters of a text that has them are the same with more after it
law take_more:
  for s: String
  for +b: String
  for n: Nat
  for e: {False{} == Nat.is_lt(String.length(s), n) : Bool}
  {String.take(s ++ b, n) == String.take(s, n) : String}

def take_more(s, b, n, e):
  match s n:
    case SNil{} 0n:
      take_none(b)
    case SNil{} 1n+m:
      M1.eq.bit.absurd(&2, {String.take(b, 1n+m) == "" : String}, e)
    case SCon{h, t} 0n:
      {==}
    case SCon{h, +t} 1n+m:
      +k = m
      Equal.cong(String, String, x => SCon{h, x}, String.take(t ++ b, k),
        String.take(t, k), take_more(t, b, k, e))

# a text's first characters and the rest are the text
law take_drop:
  for s: String
  for n: Nat
  {String.append(String.take(s, n), String.drop(s, n)) == s : String}

def take_drop(s, n):
  match s n:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+m:
      {==}
    case SCon{h, t} 0n:
      {==}
    case SCon{h, +t} 1n+m:
      +k = m
      Equal.cong(String, String, x => SCon{h, x},
        String.append(String.take(t, k), String.drop(t, k)), t, take_drop(t, k))

# what is taken so far, turned round, and what is still to take
law take_go:
  for s: String
  for +n: Nat
  for +taken: String
  {Http.octs.take.go(s, n, taken)
    == String.reverse.go(taken, String.take(s, n)) : String}

def take_go(s, n, taken):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      match n:
        case 0n:
          {==}
        case 1n+k:
          match k:
            case 0n:
              take_go(t, 0n, SCon{h, taken})
            case 1n+j:
              take_go(t, 1n+j, SCon{h, taken})

def L1.octs_take(s, n):
  take_go(s, n, "")

# all of a text's octets are the text
law take_all:
  for +s: String
  {Http.octs.take(s, Http.octs.len(s)) == s : String}

def take_all(s):
  Equal.trans(String, Http.octs.take(s, Http.octs.len(s)),
    String.take(s, Http.octs.len(s)), s,
    L1.octs_take(s, Http.octs.len(s)),
    Equal.trans(String, String.take(s, Http.octs.len(s)),
      String.take(s, String.length(s)), s,
      Equal.cong(Nat, String, n => String.take(s, n), Http.octs.len(s),
        String.length(s), L1.octs_len(s)),
      take_whole(s)))

def L1.octs_drop(s, n):
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      match n:
        case 0n:
          {==}
        case 1n+k:
          match k:
            case 0n:
              L1.octs_drop(t, 0n)
            case 1n+j:
              L1.octs_drop(t, 1n+j)
