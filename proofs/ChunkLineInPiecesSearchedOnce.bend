# proofs of laws/ChunkLineInPiecesSearchedOnce.bend
import Base
import ./lemmas/LoopsAreWalks.bend as L
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/wirespec.bend as Spec
import ../laws/ChunkLineInPiecesSearchedOnce.bend as Laws
import ../laws/JoinedPiecesAreText.bend as Joined
import ./JoinedPiecesAreText.bend as PJoined
import ./RequestsTakenInTurn.bend as PTurn
import ./HeadInPiecesSearchedOnce.bend as PHead
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/NatOrder.bend as M3
import ./lemmas/ChunksSettled.bend as Settled
import ./lemmas/WalksOverAppendedText.bend as W

# --- a text without a pattern ---

# Base's search matches a pattern as String.starts_with does
law pre_is:
  for p: String
  for s: String
  for same: Bool
  {String.contains.pre(p, s, same) == String.starts_with.go.if(p, s, same)
    : Bool}

def pre_is(p, s, same):
  match p s same:
    case SNil{} SNil{} False{}:
      {==}
    case SNil{} SCon{x, xt} False{}:
      {==}
    case SCon{y, yt} SNil{} False{}:
      {==}
    case SCon{y, yt} SCon{x, xt} False{}:
      {==}
    case SNil{} SNil{} True{}:
      {==}
    case SNil{} SCon{x, xt} True{}:
      {==}
    case SCon{y, yt} SNil{} True{}:
      {==}
    case SCon{+y, +yt} SCon{+x, +xt} True{}:
      pre_is(yt, xt, Char.is_eq(x, y))

# the search, one character on
law contains_step:
  for +h: Char
  for +t: String
  for p: String
  {String.contains(SCon{h, t}, p)
    == String.contains.if(t, p, String.starts_with(SCon{h, t}, p)) : Bool}

def contains_step(h, t, p):
  match p:
    case SNil{}:
      {==}
    case SCon{+y, +yt}:
      Equal.cong(Bool, Bool, x => String.contains.if(t, SCon{y, yt}, x),
        String.contains.pre(yt, t, Char.is_eq(h, y)),
        String.starts_with.go.if(yt, t, Char.is_eq(h, y)),
        pre_is(yt, t, Char.is_eq(h, y)))

# neither the start nor the rest of a text without it has it
law none_parts.here:
  for +t: String
  for +p: String
  for c: Bool
  for +e: {False{} == String.contains.if(t, p, c) : Bool}
  {False{} == c : Bool}

def none_parts.here(t, p, c, e):
  match c:
    case True{}:
      e
    case False{}:
      {==}

# the rest
law none_parts.after:
  for +t: String
  for +p: String
  for c: Bool
  for +e: {False{} == String.contains.if(t, p, c) : Bool}
  {False{} == String.contains(t, p) : Bool}

def none_parts.after(t, p, c, e):
  match c:
    case True{}:
      M1.eq.bit.absurd(&2, {False{} == String.contains(t, p) : Bool}, e)
    case False{}:
      e

# a text without it does not start with it
law none_here:
  for +h: Char
  for +t: String
  for +p: String
  for +e: {False{} == String.contains(SCon{h, t}, p) : Bool}
  {False{} == String.starts_with(SCon{h, t}, p) : Bool}

def none_here(h, t, p, e):
  none_parts.here(t, p, String.starts_with(SCon{h, t}, p),
    Equal.trans(Bool, False{}, String.contains(SCon{h, t}, p),
      String.contains.if(t, p, String.starts_with(SCon{h, t}, p)), e,
      contains_step(h, t, p)))

# nor is it in what follows its first character
law none_after:
  for +h: Char
  for +t: String
  for +p: String
  for +e: {False{} == String.contains(SCon{h, t}, p) : Bool}
  {False{} == String.contains(t, p) : Bool}

def none_after(h, t, p, e):
  none_parts.after(t, p, String.starts_with(SCon{h, t}, p),
    Equal.trans(Bool, False{}, String.contains(SCon{h, t}, p),
      String.contains.if(t, p, String.starts_with(SCon{h, t}, p)), e,
      contains_step(h, t, p)))

# a text without it is not cut there
law uncut:
  for s: String
  for +p: String
  for +n: Nat
  for +e: {False{} == String.contains(s, p) : Bool}
  {Http.NoCut{} == Http.divide.go(s, p, n) : Http.Cut}

def uncut(s, p, n, e):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      +here = none_here(h, t, p, e)
      +rest = uncut(t, p, n, none_after(h, t, p, e))
      %here : {Http.NoCut{} == Http.divide.step(_, h, t, n,
        _u => Http.divide.go(t, p, n)) : Http.Cut}
      Equal.cong(Http.Cut, Http.Cut, x => Http.divide.push(h, x), Http.NoCut{},
        Http.divide.go(t, p, n), rest)

# one that is not cut there is without it
law without:
  for s: String
  for +p: String
  for +n: Nat
  for +some: {False{} == String.is_empty(p) : Bool}
  for +e: {Http.NoCut{} == Http.divide.go(s, p, n) : Http.Cut}
  {False{} == String.contains(s, p) : Bool}

# the same, once it is known whether it starts there
law without.at:
  for +h: Char
  for +t: String
  for +p: String
  for +n: Nat
  for c: Bool
  for +e: {Http.NoCut{} == Http.divide.step(c, h, t, n,
    _u => Http.divide.go(t, p, n)) : Http.Cut}
  for ih: @e2: {Http.NoCut{} == Http.divide.go(t, p, n) : Http.Cut} ->
    {False{} == String.contains(t, p) : Bool}
  {False{} == String.contains.if(t, p, c) : Bool}

def without.at(h, t, p, n, c, e, ih):
  match c:
    case True{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool},
        PHead.clash(Http.NoCut{},
          Http.Cut{"", String.drop(SCon{h, t}, n)}, e))
    case False{}:
      ih(PHead.pushed(h, Http.divide.go(t, p, n), e))

def without(s, p, n, some, e):
  match s:
    case SNil{}:
      some
    case SCon{+h, +t}:
      Equal.trans(Bool, False{},
        String.contains.if(t, p, String.starts_with(SCon{h, t}, p)),
        String.contains(SCon{h, t}, p),
        without.at(h, t, p, n, String.starts_with(SCon{h, t}, p), e,
          e2 => without(t, p, n, some, e2)),
        Equal.sym(Bool, String.contains(SCon{h, t}, p),
          String.contains.if(t, p, String.starts_with(SCon{h, t}, p)),
          contains_step(h, t, p)))

# a text of four characters or more is no shorter than a pattern of four at
# most
law no_shorter:
  for m: Nat
  for +x: Nat
  for +e: {False{} == Nat.is_lt(4n, m) : Bool}
  {False{} == Nat.is_lt(1n+1n+1n+1n+x, m) : Bool}

def no_shorter(m, x, e):
  match m:
    case 0n:
      Equal.sym(Bool, Nat.is_lt(1n+1n+1n+1n+x, 0n), False{},
        M3.lt_zero(1n+1n+1n+1n+x))
    case 1n+a:
      match a:
        case 0n:
          Equal.sym(Bool, Nat.is_lt(1n+1n+1n+x, 0n), False{},
            M3.lt_zero(1n+1n+1n+x))
        case 1n+b:
          match b:
            case 0n:
              Equal.sym(Bool, Nat.is_lt(1n+1n+x, 0n), False{},
                M3.lt_zero(1n+1n+x))
            case 1n+c:
              match c:
                case 0n:
                  Equal.sym(Bool, Nat.is_lt(1n+x, 0n), False{},
                    M3.lt_zero(1n+x))
                case 1n+d:
                  match d:
                    case 0n:
                      Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, M3.lt_zero(x))
                    case 1n+f:
                      M1.eq.bit.absurd(&2, {False{}
                        == Nat.is_lt(1n+1n+1n+1n+x, 1n+1n+1n+1n+1n+f) : Bool}, e)

# a pattern of four characters at most that is neither in a text nor in its
# end with more after it is not in the two together
law unfound:
  for s: String
  for +p: String
  for +b: String
  for +short: {False{} == Nat.is_lt(4n, String.length(p)) : Bool}
  for +open: {False{} == String.contains(s, p) : Bool}
  for +end: {False{} == String.contains(Step.step.tail(s) ++ b, p) : Bool}
  {False{} == String.contains(s ++ b, p) : Bool}

# the step of it, past the first character of a text of four or more
law unfound.at:
  for +h: Char
  for +t: String
  for +p: String
  for +b: String
  for +long: {False{} == Nat.is_lt(1n+String.length(t), String.length(p))
    : Bool}
  for +here: {False{} == String.starts_with(SCon{h, t}, p) : Bool}
  for +rest: {False{} == String.contains(t ++ b, p) : Bool}
  {False{} == String.contains(SCon{h, t ++ b}, p) : Bool}

def unfound.at(h, t, p, b, long, here, rest):
  +same = Equal.trans(Bool, False{}, String.starts_with(SCon{h, t}, p),
    String.starts_with(SCon{h, t} ++ b, p), here,
    Equal.sym(Bool, String.starts_with(SCon{h, t} ++ b, p),
      String.starts_with(SCon{h, t}, p), W.sw_long(SCon{h, t}, p, b, long)))
  +out = {Equal.trans(Bool, False{}, String.contains(t ++ b, p),
    String.contains.if(t ++ b, p, False{}), rest, {==})
    : {False{} == String.contains.if(t ++ b, p, False{}) : Bool}}
  +in = {Equal.trans(Bool, False{},
    String.contains.if(t ++ b, p, String.starts_with(SCon{h, t} ++ b, p)),
    String.contains(SCon{h, t ++ b}, p),
    Equal.trans(Bool, False{}, String.contains.if(t ++ b, p, False{}),
      String.contains.if(t ++ b, p, String.starts_with(SCon{h, t} ++ b, p)),
      out, Equal.cong(Bool, Bool, x => String.contains.if(t ++ b, p, x),
        False{}, String.starts_with(SCon{h, t} ++ b, p), same)),
    Equal.sym(Bool, String.contains(SCon{h, t ++ b}, p),
      String.contains.if(t ++ b, p, String.starts_with(SCon{h, t} ++ b, p)),
      contains_step(h, t ++ b, p)))
    : {False{} == String.contains(SCon{h, t ++ b}, p) : Bool}}
  in

def unfound(s, p, b, short, open, end):
  match s:
    case SNil{}:
      end
    case SCon{+h, +t}:
      match t:
        case SNil{}:
          end
        case SCon{+i, +u}:
          match u:
            case SNil{}:
              end
            case SCon{+j, +v}:
              match v:
                case SNil{}:
                  end
                case SCon{+k, +x}:
                  +r = {SCon{i, SCon{j, SCon{k, x}}} : String}
                  +near = {Equal.trans(Bool, False{},
                    String.contains(Step.step.tail(SCon{h, r}) ++ b, p),
                    String.contains(Step.step.tail(r) ++ b, p), end,
                    Equal.cong(String, Bool, y => String.contains(y ++ b, p),
                      Step.step.tail(SCon{h, r}), Step.step.tail(r),
                      PHead.tail_step(h, i, j, k, x)))
                    : {False{} == String.contains(Step.step.tail(r) ++ b, p)
                      : Bool}}
                  unfound.at(h, r, p, b,
                    no_shorter(String.length(p), String.length(x), short),
                    none_here(h, r, p, open),
                    unfound(t, p, b, short, none_after(h, r, p, open), near))

# --- a trailer section ---

# a section that has not ended is one with no blank line from the size line's
# CRLF on
law trailer_blank:
  for +after: String
  for c: Bool
  for +ec: {c == String.starts_with(after, "\r\n") : Bool}
  {Bool.or(c, String.contains(after, "\r\n\r\n"))
    == String.contains.if(SCon{'\n', after}, "\r\n\r\n", c) : Bool}

def trailer_blank(after, c, ec):
  match c:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, String.contains.pre("\n\r\n", after, False{}), False{},
        pre_is("\n\r\n", after, False{}))
        : {String.contains(after, "\r\n\r\n")
          == String.contains.if(after, "\r\n\r\n", _) : Bool}
      {==}

# the same, of the section's own test
law trailer_is:
  for +after: String
  {Http.chunks.trailer(after) == String.contains("\r\n" ++ after, "\r\n\r\n")
    : Bool}

def trailer_is(after):
  Equal.trans(Bool, Http.chunks.trailer(after),
    String.contains.if(SCon{'\n', after}, "\r\n\r\n",
      String.starts_with(after, "\r\n")),
    String.contains("\r\n" ++ after, "\r\n\r\n"),
    trailer_blank(after, String.starts_with(after, "\r\n"), {==}),
    Equal.sym(Bool, String.contains("\r\n" ++ after, "\r\n\r\n"),
      String.contains.if(SCon{'\n', after}, "\r\n\r\n",
        String.starts_with(after, "\r\n")),
      contains_step('\r', SCon{'\n', after}, "\r\n\r\n")))

# --- the walk and the gate ---

# a text of fewer octets than n has not n of them
law has_short:
  for s: String
  for +n: Nat
  for +e: {True{} == Nat.is_lt(String.length(s), n) : Bool}
  {Http.octs.has(s, n) == False{} : Bool}

def has_short(s, n, e):
  match s n:
    case SNil{} 0n:
      M1.eq.bit.absurd(&2, {Http.octs.has("", 0n) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case SNil{} 1n+m:
      {==}
    case SCon{+h, +t} 0n:
      M1.eq.bit.absurd(&2, {Http.octs.has(SCon{h, t}, 0n) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case SCon{+h, +t} 1n+m:
      match m:
        case 0n:
          M1.eq.bit.absurd(&2, {Http.octs.has(SCon{h, t}, 1n) == False{} : Bool},
            Equal.trans(Bool, False{}, Nat.is_lt(String.length(t), 0n), True{},
              Equal.sym(Bool, Nat.is_lt(String.length(t), 0n), False{},
                M3.lt_zero(String.length(t))),
              Equal.sym(Bool, True{}, Nat.is_lt(String.length(t), 0n), e)))
        case 1n+k:
          has_short(t, 1n+k, e)

# the state once a walk that waited goes on waiting, within every limit
law waits_on:
  for +f: Nat
  for +s: String
  for +b: String
  for +cap: Nat
  for +most: Nat
  for +octets: Nat
  for +walks: {Http.walk(1n+Nat.add(f, String.length(b)), s ++ b)
    == Http.Hold{1n+Nat.add(f, String.length(b)), s ++ b} : Http.Walk}
  for +short: {True{} == Nat.is_lt(String.length(s ++ b), 65536n) : Bool}
  for +small: {False{} == Step.step.large(cap, octets) : Bool}
  {Step.step.read.more(Laws.holds(s, f, cap, most), b, octets)
    == Laws.holds(s ++ b, Nat.add(f, String.length(b)), cap, most)
    : Step.Reading}

def waits_on(f, s, b, cap, most, octets, walks, short, small):
  %Equal.sym(Http.Walk,
    Http.walk(1n+Nat.add(f, String.length(b)), s ++ b),
    Http.Hold{1n+Nat.add(f, String.length(b)), s ++ b}, walks)
    : {Step.Reading{Step.Body{Http.Walking{_}},
        Step.step.gate.more(most, Step.Open{cap},
          Step.Body{Http.Walking{Http.Hold{1n+f, s}}}, b,
          Step.Body{Http.Walking{_}}, octets), most}
      == Laws.holds(s ++ b, Nat.add(f, String.length(b)), cap, most)
      : Step.Reading}
  %small : {Step.Reading{Step.Body{Http.Walking{Http.Hold{
        1n+Nat.add(f, String.length(b)), s ++ b}}},
      Step.step.gate.body(_, Http.octs.has(s ++ b, Step.step.head.most()), cap),
      most}
    == Laws.holds(s ++ b, Nat.add(f, String.length(b)), cap, most)
    : Step.Reading}
  %Equal.sym(Bool, Http.octs.has(s ++ b, 65536n), False{},
    has_short(s ++ b, 65536n, short))
    : {Step.Reading{Step.Body{Http.Walking{Http.Hold{
          1n+Nat.add(f, String.length(b)), s ++ b}}},
        Step.step.gate.body(False{}, _, cap), most}
      == Laws.holds(s ++ b, Nat.add(f, String.length(b)), cap, most)
      : Step.Reading}
  {==}

# a walk at a text with no CRLF waits there
law line_walks:
  for +g: Nat
  for +s: String
  for +e: {Http.NoCut{} == Http.divide(s, "\r\n") : Http.Cut}
  {Http.walk(1n+g, s) == Http.Hold{1n+g, s} : Http.Walk}

def line_walks(g, s, e):
  %e : {Http.walk.at(g, s, _, x => Http.walk(g, x)) == Http.Hold{1n+g, s}
    : Http.Walk}
  {==}

# and so does one at a last chunk whose trailer section has not ended
law last_walks:
  for +g: Nat
  for +s: String
  for +before: String
  for +after: String
  for +cut: {Http.Cut{before, after} == Http.divide(s, "\r\n") : Http.Cut}
  for +well: {True{} == Http.hex.well(Http.chunks.token(before)) : Bool}
  for +last: {True{} == Nat.is_eq(Http.hexlen(before), 0n) : Bool}
  for +open: {False{} == Http.chunks.trailer(after) : Bool}
  {Http.walk(1n+g, s) == Http.Hold{1n+g, s} : Http.Walk}

def last_walks(g, s, before, after, cut, well, last, open):
  %cut : {Http.walk.at(g, s, _, x => Http.walk(g, x)) == Http.Hold{1n+g, s}
    : Http.Walk}
  %well : {Http.walk.hex(g, s, before, after, _, x => Http.walk(g, x))
    == Http.Hold{1n+g, s} : Http.Walk}
  %last : {Http.walk.size(g, s, after, Http.hexlen(before), _,
      x => Http.walk(g, x))
    == Http.Hold{1n+g, s} : Http.Walk}
  %open : {Http.walk.trail(g, s, _) == Http.Hold{1n+g, s} : Http.Walk}
  {==}

# --- what a quiet piece says of a line ---

# the three tests of it
law quiet_parts.short:
  for +x: Bool
  for +y: Bool
  for +e: {True{} == Bool.and(x, y) : Bool}
  {True{} == x : Bool}

def quiet_parts.short(x, y, e):
  match x:
    case True{}:
      {==}
    case False{}:
      e

# the other of two
law quiet_parts.rest:
  for +x: Bool
  for +y: Bool
  for +e: {True{} == Bool.and(x, y) : Bool}
  {True{} == y : Bool}

def quiet_parts.rest(x, y, e):
  match x:
    case True{}:
      e
    case False{}:
      M1.eq.bit.absurd(&2, {True{} == y : Bool}, Equal.sym(Bool, True{},
        False{}, e))

# the negation of what holds not
law denied:
  for x: Bool
  for +e: {True{} == Bool.not(x) : Bool}
  {False{} == x : Bool}

def denied(x, e):
  match x:
    case True{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, e))
    case False{}:
      {==}

# a quiet piece leaves the line short of 65536 octets
law quiet_short:
  for +s: String
  for +b: String
  for +large: Bool
  for +found: Bool
  for +quiet: {True{} == Bool.and(
    Nat.is_lt(Nat.add(String.length(b), String.length(s)), 65536n),
    Bool.and(Bool.not(large), Bool.not(found))) : Bool}
  {True{} == Nat.is_lt(String.length(s ++ b), 65536n) : Bool}

def quiet_short(s, b, large, found, quiet):
  +sum = Nat.add(String.length(b), String.length(s))
  +same = Equal.trans(Nat, sum, Nat.add(String.length(s), String.length(b)),
    String.length(s ++ b),
    PTurn.add_comm(String.length(b), String.length(s)),
    Equal.sym(Nat, String.length(s ++ b),
      Nat.add(String.length(s), String.length(b)), W.len_app(s, b)))
  %same : {True{} == Nat.is_lt(_, 65536n) : Bool}
  quiet_parts.short(Nat.is_lt(sum, 65536n),
    Bool.and(Bool.not(large), Bool.not(found)), quiet)

# it leaves the request within its limit
law quiet_small:
  for +x: Bool
  for +large: Bool
  for +found: Bool
  for +quiet: {True{} == Bool.and(x,
    Bool.and(Bool.not(large), Bool.not(found))) : Bool}
  {False{} == large : Bool}

def quiet_small(x, large, found, quiet):
  denied(large, quiet_parts.short(Bool.not(large), Bool.not(found),
    quiet_parts.rest(x, Bool.and(Bool.not(large), Bool.not(found)), quiet)))

# and it brings no end of the line
law quiet_none:
  for +x: Bool
  for +large: Bool
  for +found: Bool
  for +quiet: {True{} == Bool.and(x,
    Bool.and(Bool.not(large), Bool.not(found))) : Bool}
  {False{} == found : Bool}

def quiet_none(x, large, found, quiet):
  denied(found, quiet_parts.rest(Bool.not(large), Bool.not(found),
    quiet_parts.rest(x, Bool.and(Bool.not(large), Bool.not(found)), quiet)))

# --- the pieces ---

# a piece more is that text more
law join_more:
  for +line: List<&2, String>
  for +b: String
  {Spec.wire.join(line) ++ b == Spec.wire.join(b <> line) : String}

def join_more(line, b):
  Equal.trans(String, Spec.wire.join(line) ++ b, Spec.wire.joined(line) ++ b,
    Spec.wire.join(b <> line),
    Equal.cong(String, String, x => x ++ b, Spec.wire.join(line),
      Spec.wire.joined(line), Joined.join_joined(line)),
    Equal.sym(String, Spec.wire.join(b <> line), Spec.wire.joined(b <> line),
      Joined.join_joined(b <> line)))

# one piece is its own text
law join_one:
  for +s: String
  {s == Spec.wire.join([s]) : String}

def join_one(s):
  Equal.sym(String, s ++ "", s, PJoined.app_nil(s))

# --- the laws ---

def Laws.size_kept(rest, fuel, cap, most, open):
  +none = without(rest, "\r\n", 2n, {==},
    Equal.trans(Http.Cut, Http.NoCut{}, Http.divide(rest, "\r\n"),
      Http.divide.go(rest, "\r\n", 2n), open, L.divide(rest, "\r\n")))
  +kept = {Equal.cong(String, Step.Stand,
    x => Step.Unline{"\r\n", Step.step.tail(x), String.length(x), fuel, [rest],
      cap, most},
    rest, Spec.wire.join([rest]), join_one(rest))
    : {Step.step.unline("\r\n", rest, rest, fuel, cap, most)
      == Laws.size_line([rest], fuel, cap, most) : Step.Stand}}
  %open : {Step.step.stand.line(rest, _, fuel, cap, most)
    == Laws.size_line([rest], fuel, cap, most) : Step.Stand}
    & {False{} == String.contains(rest, "\r\n") : Bool}
  (kept, none)

def Laws.trailer_kept(rest, before, after, fuel, cap, most, cut):
  %cut : {Step.step.stand.line(rest, _, fuel, cap, most)
    == Laws.trailer_line(after, [rest], fuel, cap, most) : Step.Stand}
  Equal.cong(String, Step.Stand,
    x => Step.Unline{"\r\n\r\n", Step.step.tail("\r\n" ++ after),
      String.length(x), fuel, [rest], cap, most},
    rest, Spec.wire.join([rest]), join_one(rest))

def Laws.line_read(pat, end, size, fuel, line, cap, most, text):
  {==}

# no CRLF is in a size line and a quiet piece
law size_open:
  for +s: String
  for +b: String
  for +open: {False{} == String.contains(s, "\r\n") : Bool}
  for +none: {False{} == String.contains(Step.step.tail(s) ++ b, "\r\n")
    : Bool}
  {False{} == String.contains(s ++ b, "\r\n") : Bool}

def size_open(s, b, open, none):
  unfound(s, "\r\n", b, {==}, open, none)

def Laws.size_stands(line, b, fuel, cap, most, octets, open, quiet):
  +s = Spec.wire.join(line)
  +large = Step.step.large(cap, octets)
  +found = String.contains(Step.step.tail(s) ++ b, "\r\n")
  +short = quiet_short(s, b, large, found, quiet)
  +small = quiet_small(Nat.is_lt(Nat.add(String.length(b), String.length(s)),
    65536n), large, found, quiet)
  +none = quiet_none(Nat.is_lt(Nat.add(String.length(b), String.length(s)),
    65536n), large, found, quiet)
  +on = size_open(s, b, open, none)
  +walks = line_walks(Nat.add(fuel, String.length(b)), s ++ b,
    Equal.trans(Http.Cut, Http.NoCut{},
      Http.divide.go(s ++ b, "\r\n", 2n), Http.divide(s ++ b, "\r\n"),
      uncut(s ++ b, "\r\n", 2n, on), L.walk(s ++ b, "\r\n")))
  %join_more(line, b) : {Step.step.read.more(Laws.holds(s, fuel, cap, most), b,
      octets)
    == Laws.holds(_, Nat.add(String.length(b), fuel), cap, most)
    : Step.Reading}
  %PTurn.add_comm(fuel, String.length(b))
    : {Step.step.read.more(Laws.holds(s, fuel, cap, most), b, octets)
      == Laws.holds(s ++ b, _, cap, most) : Step.Reading}
  waits_on(fuel, s, b, cap, most, octets, walks, short, small)

def Laws.size_goes_on(line, b, fuel, cap, most, octets, open, quiet):
  +s = Spec.wire.join(line)
  +large = Step.step.large(cap, octets)
  +found = String.contains(Step.step.tail(s) ++ b, "\r\n")
  +none = quiet_none(Nat.is_lt(Nat.add(String.length(b), String.length(s)),
    65536n), large, found, quiet)
  +on = size_open(s, b, open, none)
  +len = Equal.trans(Nat, Nat.add(String.length(b), String.length(s)),
    Nat.add(String.length(s), String.length(b)), String.length(s ++ b),
    PTurn.add_comm(String.length(b), String.length(s)),
    Equal.sym(Nat, String.length(s ++ b),
      Nat.add(String.length(s), String.length(b)), W.len_app(s, b)))
  %join_more(line, b) : {Step.step.stand.more(
      Laws.size_line(line, fuel, cap, most), b)
    == Step.Unline{"\r\n", Step.step.tail(_), String.length(_),
      Nat.add(String.length(b), fuel), b <> line, cap, most} : Step.Stand}
    & {False{} == String.contains(_, "\r\n") : Bool}
  %PHead.tail_app(s, b) : {Step.step.stand.more(
      Laws.size_line(line, fuel, cap, most), b)
    == Step.Unline{"\r\n", _, String.length(s ++ b),
      Nat.add(String.length(b), fuel), b <> line, cap, most} : Step.Stand}
    & {False{} == String.contains(s ++ b, "\r\n") : Bool}
  %len : {Step.step.stand.more(Laws.size_line(line, fuel, cap, most), b)
    == Step.Unline{"\r\n", Step.step.tail(Step.step.tail(s) ++ b), _,
      Nat.add(String.length(b), fuel), b <> line, cap, most} : Step.Stand}
    & {False{} == String.contains(s ++ b, "\r\n") : Bool}
  ({==}, on)

# no blank line is in a trailer section and a quiet piece
law trailer_open:
  for +after: String
  for +b: String
  for +open: {False{} == Http.chunks.trailer(after) : Bool}
  for +none: {False{} == String.contains(
    Step.step.tail("\r\n" ++ after) ++ b, "\r\n\r\n") : Bool}
  {False{} == Http.chunks.trailer(after ++ b) : Bool}

def trailer_open(after, b, open, none):
  +before = {Equal.trans(Bool, False{}, Http.chunks.trailer(after),
    String.contains("\r\n" ++ after, "\r\n\r\n"), open, trailer_is(after))
    : {False{} == String.contains("\r\n" ++ after, "\r\n\r\n") : Bool}}
  Equal.trans(Bool, False{},
    String.contains("\r\n" ++ (after ++ b), "\r\n\r\n"),
    Http.chunks.trailer(after ++ b),
    unfound("\r\n" ++ after, "\r\n\r\n", b, {==}, before, none),
    Equal.sym(Bool, Http.chunks.trailer(after ++ b),
      String.contains("\r\n" ++ (after ++ b), "\r\n\r\n"),
      trailer_is(after ++ b)))

def Laws.trailer_stands(
  line,
  before,
  after,
  b,
  fuel,
  cap,
  most,
  octets,
  cut,
  well,
  last,
  open,
  quiet
):
  +s = Spec.wire.join(line)
  +large = Step.step.large(cap, octets)
  +found = String.contains(Step.step.tail("\r\n" ++ after) ++ b, "\r\n\r\n")
  +short = quiet_short(s, b, large, found, quiet)
  +small = quiet_small(Nat.is_lt(Nat.add(String.length(b), String.length(s)),
    65536n), large, found, quiet)
  +none = quiet_none(Nat.is_lt(Nat.add(String.length(b), String.length(s)),
    65536n), large, found, quiet)
  +moved = {Equal.sym(Http.Cut, Http.divide(s ++ b, "\r\n"),
    Http.Cut{before, after ++ b},
    Settled.cut_more(s, "\r\n", b, before, after, cut))
    : {Http.Cut{before, after ++ b} == Http.divide(s ++ b, "\r\n") : Http.Cut}}
  +walks = last_walks(Nat.add(fuel, String.length(b)), s ++ b, before,
    after ++ b, moved, well, last, trailer_open(after, b, open, none))
  %join_more(line, b) : {Step.step.read.more(Laws.holds(s, fuel, cap, most), b,
      octets)
    == Laws.holds(_, Nat.add(String.length(b), fuel), cap, most)
    : Step.Reading}
  %PTurn.add_comm(fuel, String.length(b))
    : {Step.step.read.more(Laws.holds(s, fuel, cap, most), b, octets)
      == Laws.holds(s ++ b, _, cap, most) : Step.Reading}
  waits_on(fuel, s, b, cap, most, octets, walks, short, small)

def Laws.trailer_goes_on(
  line,
  before,
  after,
  b,
  fuel,
  cap,
  most,
  octets,
  cut,
  open,
  quiet
):
  +s = Spec.wire.join(line)
  +large = Step.step.large(cap, octets)
  +found = String.contains(Step.step.tail("\r\n" ++ after) ++ b, "\r\n\r\n")
  +none = quiet_none(Nat.is_lt(Nat.add(String.length(b), String.length(s)),
    65536n), large, found, quiet)
  +moved = {Equal.sym(Http.Cut, Http.divide(s ++ b, "\r\n"),
    Http.Cut{before, after ++ b},
    Settled.cut_more(s, "\r\n", b, before, after, cut))
    : {Http.Cut{before, after ++ b} == Http.divide(s ++ b, "\r\n") : Http.Cut}}
  +on = trailer_open(after, b, open, none)
  +len = Equal.trans(Nat, Nat.add(String.length(b), String.length(s)),
    Nat.add(String.length(s), String.length(b)), String.length(s ++ b),
    PTurn.add_comm(String.length(b), String.length(s)),
    Equal.sym(Nat, String.length(s ++ b),
      Nat.add(String.length(s), String.length(b)), W.len_app(s, b)))
  %join_more(line, b) : {Step.step.stand.more(
      Laws.trailer_line(after, line, fuel, cap, most), b)
    == Step.Unline{"\r\n\r\n", Step.step.tail("\r\n" ++ (after ++ b)),
      String.length(_), Nat.add(String.length(b), fuel), b <> line, cap, most}
    : Step.Stand}
    & {Http.Cut{before, after ++ b} == Http.divide(_, "\r\n") : Http.Cut}
    & {False{} == Http.chunks.trailer(after ++ b) : Bool}
  %PHead.tail_app("\r\n" ++ after, b) : {Step.step.stand.more(
      Laws.trailer_line(after, line, fuel, cap, most), b)
    == Step.Unline{"\r\n\r\n", _, String.length(s ++ b),
      Nat.add(String.length(b), fuel), b <> line, cap, most} : Step.Stand}
    & {Http.Cut{before, after ++ b} == Http.divide(s ++ b, "\r\n") : Http.Cut}
    & {False{} == Http.chunks.trailer(after ++ b) : Bool}
  %len : {Step.step.stand.more(Laws.trailer_line(after, line, fuel, cap, most),
      b)
    == Step.Unline{"\r\n\r\n",
      Step.step.tail(Step.step.tail("\r\n" ++ after) ++ b), _,
      Nat.add(String.length(b), fuel), b <> line, cap, most} : Step.Stand}
    & {Http.Cut{before, after ++ b} == Http.divide(s ++ b, "\r\n") : Http.Cut}
    & {False{} == Http.chunks.trailer(after ++ b) : Bool}
  ({==}, (moved, on))

def Laws.line_long(pat, end, size, fuel, line, cap, most, b, octets, big):
  %big : {Bool.and(_, Bool.and(Bool.not(Step.step.large(cap, octets)),
    Bool.not(String.contains(end ++ b, pat)))) == False{} : Bool}
  {==}

# a test that fails in the middle fails all three
law middle:
  for x: Bool
  for +y: Bool
  {Bool.and(x, Bool.and(False{}, y)) == False{} : Bool}

def middle(x, y):
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.line_large(pat, end, size, fuel, line, cap, most, b, octets, over):
  %over : {Bool.and(Nat.is_lt(Nat.add(String.length(b), size), 65536n),
    Bool.and(Bool.not(_), Bool.not(String.contains(end ++ b, pat))))
    == False{} : Bool}
  middle(Nat.is_lt(Nat.add(String.length(b), size), 65536n),
    Bool.not(String.contains(end ++ b, pat)))
