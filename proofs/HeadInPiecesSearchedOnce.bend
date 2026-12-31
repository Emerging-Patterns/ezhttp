# proofs of laws/HeadInPiecesSearchedOnce.bend
import Base
import ./lemmas/LoopsAreWalks.bend as L
import ../src/expect.bend as Expect
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/wirespec.bend as Spec
import ../laws/HeadInPiecesSearchedOnce.bend as Laws
import ./JoinedPiecesAreText.bend as PJoined
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/NatOrder.bend as M3
import ./lemmas/WalksOverAppendedText.bend as W

# two different cuts are not the same
law clash:
  for +x: Http.Cut
  for +y: Http.Cut
  for +e: {x == y : Http.Cut}
  {W.cut.is(x) == W.cut.is(y) : Bool}

def clash(x, y, e):
  Equal.cong(Http.Cut, Bool, c => W.cut.is(c), x, y, e)

# a text with no blank line in it is not cut
law unbroken_is:
  for c: Http.Cut
  for +e: {True{} == Step.step.unbroken(c) : Bool}
  {Http.NoCut{} == c : Http.Cut}

def unbroken_is(c, e):
  match c:
    case Http.NoCut{}:
      {==}
    case Http.Cut{before, after}:
      M1.eq.bit.absurd(&2, {Http.NoCut{} == Http.Cut{before, after} : Http.Cut},
        Equal.sym(Bool, True{}, False{}, e))

# what follows the first character has none when the whole has none
law pushed:
  for +h: Char
  for r: Http.Cut
  for +e: {Http.NoCut{} == Http.divide.push(h, r) : Http.Cut}
  {Http.NoCut{} == r : Http.Cut}

def pushed(_h, r, e):
  match r:
    case Http.NoCut{}:
      {==}
    case Http.Cut{x, y}:
      M1.eq.bit.absurd(&2, {Http.NoCut{} == Http.Cut{x, y} : Http.Cut},
        clash(Http.NoCut{}, Http.Cut{SCon{_h, x}, y}, e))

# a text of four characters or more with no blank line: there is none at its
# start, and none with more text after it unless the rest then has one
law passed.go:
  for +h: Char
  for +t: String
  for +b: String
  for c: Bool
  for +ec: {c == String.starts_with(SCon{h, t}, "\r\n\r\n") : Bool}
  for +long: {False{} == Nat.is_lt(1n+String.length(t), 4n) : Bool}
  for +open: {Http.NoCut{} == Http.divide.step(c, h, t, 4n,
    _u => Http.divide.go(t, "\r\n\r\n", 4n)) : Http.Cut}
  for ih: @e: {Http.NoCut{} == Http.divide.go(t, "\r\n\r\n", 4n) : Http.Cut} ->
    {Http.NoCut{} == Http.divide.go(t ++ b, "\r\n\r\n", 4n) : Http.Cut}
  {Http.NoCut{} == Http.divide.go(SCon{h, t ++ b}, "\r\n\r\n", 4n) : Http.Cut}

def passed.go(h, t, b, c, ec, long, open, ih):
  match c:
    case True{}:
      M1.eq.bit.absurd(&2, {Http.NoCut{}
        == Http.divide.go(SCon{h, t ++ b}, "\r\n\r\n", 4n) : Http.Cut},
        clash(Http.NoCut{},
          Http.Cut{"", String.drop(SCon{h, t}, 4n)}, open))
    case False{}:
      +same = Equal.trans(Bool, String.starts_with(SCon{h, t} ++ b, "\r\n\r\n"),
        String.starts_with(SCon{h, t}, "\r\n\r\n"), False{},
        W.sw_long(SCon{h, t}, "\r\n\r\n", b, long),
        Equal.sym(Bool, False{}, String.starts_with(SCon{h, t}, "\r\n\r\n"), ec))
      +rest = ih(pushed(h, Http.divide.go(t, "\r\n\r\n", 4n), open))
      %Equal.sym(Bool, String.starts_with(SCon{h, t} ++ b, "\r\n\r\n"), False{},
        same)
        : {Http.NoCut{} == Http.divide.step(_, h, t ++ b, 4n,
          _u => Http.divide.go(t ++ b, "\r\n\r\n", 4n)) : Http.Cut}
      Equal.cong(Http.Cut, Http.Cut, x => Http.divide.push(h, x), Http.NoCut{},
        Http.divide.go(t ++ b, "\r\n\r\n", 4n), rest)

law passed:
  for +h: Char
  for +t: String
  for +b: String
  for c: Bool
  for +ec: {c == String.starts_with(SCon{h, t}, "\r\n\r\n") : Bool}
  for +long: {False{} == Nat.is_lt(1n+String.length(t), 4n) : Bool}
  for +open: {Http.NoCut{} == Http.divide.step(c, h, t, 4n,
    _u => Http.divide.go(t, "\r\n\r\n", 4n)) : Http.Cut}
  for ih: @e: {Http.NoCut{} == Http.divide(t, "\r\n\r\n") : Http.Cut} ->
    {Http.NoCut{} == Http.divide(t ++ b, "\r\n\r\n") : Http.Cut}
  {Http.NoCut{} == Http.divide(SCon{h, t ++ b}, "\r\n\r\n") : Http.Cut}

def passed(h, t, b, c, ec, long, open, ih):
  +x = {SCon{h, t ++ b} : String}
  %L.walk(x, "\r\n\r\n") : {Http.NoCut{} == _ : Http.Cut}
  passed.go(h, t, b, c, ec, long, open,
    e => Equal.trans(Http.Cut, Http.NoCut{},
      Http.divide(t ++ b, "\r\n\r\n"),
      Http.divide.go(t ++ b, "\r\n\r\n", 4n),
      ih(Equal.trans(Http.Cut, Http.NoCut{},
        Http.divide.go(t, "\r\n\r\n", 4n), Http.divide(t, "\r\n\r\n"),
        e, L.walk(t, "\r\n\r\n"))),
      L.divide(t ++ b, "\r\n\r\n")))

# the end of a text of four characters or more is the end of what follows its
# first
law tail_step:
  for +h: Char
  for +i: Char
  for +j: Char
  for +k: Char
  for +x: String
  {Step.step.tail(SCon{h, SCon{i, SCon{j, SCon{k, x}}}})
    == Step.step.tail(SCon{i, SCon{j, SCon{k, x}}}) : String}

def tail_step(h, i, j, k, x):
  %Equal.sym(Nat, Nat.sub(String.length(x), 0n), String.length(x),
    M3.sub_zero(String.length(x)))
    : {String.drop(SCon{i, SCon{j, SCon{k, x}}}, String.length(x))
      == String.drop(SCon{i, SCon{j, SCon{k, x}}}, _) : String}
  {==}

# a blank line that is in neither a text nor its end with more after it is not
# in the two together
law unended.go:
  for s: String
  for +b: String
  for +open: {Http.NoCut{} == Http.divide.go(s, "\r\n\r\n", 4n) : Http.Cut}
  for +end: {Http.NoCut{} == Http.divide.go(Step.step.tail(s) ++ b, "\r\n\r\n", 4n)
    : Http.Cut}
  {Http.NoCut{} == Http.divide.go(s ++ b, "\r\n\r\n", 4n) : Http.Cut}

def unended.go(s, b, open, end):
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
                  +near = {Equal.trans(Http.Cut, Http.NoCut{},
                    Http.divide.go(Step.step.tail(SCon{h, r}) ++ b, "\r\n\r\n", 4n),
                    Http.divide.go(Step.step.tail(r) ++ b, "\r\n\r\n", 4n), end,
                    Equal.cong(String, Http.Cut,
                      y => Http.divide.go(y ++ b, "\r\n\r\n", 4n),
                      Step.step.tail(SCon{h, r}), Step.step.tail(r),
                      tail_step(h, i, j, k, x)))
                    : {Http.NoCut{}
                      == Http.divide.go(Step.step.tail(r) ++ b, "\r\n\r\n", 4n)
                      : Http.Cut}}
                  passed.go(h, r, b, String.starts_with(SCon{h, r}, "\r\n\r\n"),
                    {==}, Equal.sym(Bool, Nat.is_lt(String.length(x), 0n),
                      False{}, M3.lt_zero(String.length(x))), open,
                    e => unended.go(t, b, e, near))

law unended:
  for +s: String
  for +b: String
  for +open: {Http.NoCut{} == Http.divide(s, "\r\n\r\n") : Http.Cut}
  for +end: {Http.NoCut{} == Http.divide(Step.step.tail(s) ++ b, "\r\n\r\n")
    : Http.Cut}
  {Http.NoCut{} == Http.divide(s ++ b, "\r\n\r\n") : Http.Cut}

def unended(s, b, open, end):
  %L.walk(s ++ b, "\r\n\r\n") : {Http.NoCut{} == _ : Http.Cut}
  unended.go(s, b,
    Equal.trans(Http.Cut, Http.NoCut{}, Http.divide(s, "\r\n\r\n"),
      Http.divide.go(s, "\r\n\r\n", 4n), open,
      L.divide(s, "\r\n\r\n")),
    Equal.trans(Http.Cut, Http.NoCut{},
      Http.divide(Step.step.tail(s) ++ b, "\r\n\r\n"),
      Http.divide.go(Step.step.tail(s) ++ b, "\r\n\r\n", 4n), end,
      L.divide(Step.step.tail(s) ++ b, "\r\n\r\n")))

# the end of a text's end and more is the end of the two together
law tail_app:
  for s: String
  for +b: String
  {Step.step.tail(Step.step.tail(s) ++ b) == Step.step.tail(s ++ b) : String}

def tail_app(s, b):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      match t:
        case SNil{}:
          {==}
        case SCon{+i, +u}:
          match u:
            case SNil{}:
              {==}
            case SCon{+j, +v}:
              match v:
                case SNil{}:
                  {==}
                case SCon{+k, +x}:
                  +r = {SCon{i, SCon{j, SCon{k, x}}} : String}
                  Equal.trans(String, Step.step.tail(
                      Step.step.tail(SCon{h, r}) ++ b),
                    Step.step.tail(Step.step.tail(r) ++ b),
                    Step.step.tail(SCon{h, r} ++ b),
                    Equal.cong(String, String,
                      y => Step.step.tail(y ++ b),
                      Step.step.tail(SCon{h, r}), Step.step.tail(r),
                      tail_step(h, i, j, k, x)),
                    Equal.trans(String, Step.step.tail(Step.step.tail(r) ++ b),
                      Step.step.tail(r ++ b), Step.step.tail(SCon{h, r} ++ b),
                      tail_app(t, b),
                      Equal.sym(String, Step.step.tail(SCon{h, r} ++ b),
                        Step.step.tail(r ++ b),
                        tail_step(h, i, j, k, x ++ b))))

# a quiet piece says the head is within its limit
law quiet_small:
  for +raw: String
  for +b: String
  for +octets: Nat
  for +quiet: {True{} == Bool.and(Nat.is_lt(octets, 65536n),
    Step.step.unbroken(Http.divide(Step.step.tail(raw) ++ b, "\r\n\r\n")))
    : Bool}
  {True{} == Nat.is_lt(octets, 65536n) : Bool}

def quiet_small(raw, b, octets, quiet):
  +small = Nat.is_lt(octets, 65536n)
  +end = Step.step.unbroken(Http.divide(Step.step.tail(raw) ++ b, "\r\n\r\n"))
  Equal.sym(Bool, small, True{}, M1.eq.and.left(small, end,
    Equal.sym(Bool, True{}, Bool.and(small, end), quiet)))

# and that no blank line is in the end and the piece
law quiet_end:
  for +raw: String
  for +b: String
  for +octets: Nat
  for +quiet: {True{} == Bool.and(Nat.is_lt(octets, 65536n),
    Step.step.unbroken(Http.divide(Step.step.tail(raw) ++ b, "\r\n\r\n")))
    : Bool}
  {Http.NoCut{} == Http.divide(Step.step.tail(raw) ++ b, "\r\n\r\n")
    : Http.Cut}

def quiet_end(raw, b, octets, quiet):
  +small = Nat.is_lt(octets, 65536n)
  +end = Step.step.unbroken(Http.divide(Step.step.tail(raw) ++ b, "\r\n\r\n"))
  unbroken_is(Http.divide(Step.step.tail(raw) ++ b, "\r\n\r\n"),
    Equal.sym(Bool, end, True{}, M1.eq.and.right(small, end,
      Equal.sym(Bool, True{}, Bool.and(small, end), quiet))))

def Laws.quiet_open(raw, b, most, octets, open, quiet):
  unended(raw, b, open, quiet_end(raw, b, octets, quiet))

def Laws.quiet_stands(raw, b, most, octets, open, quiet):
  +none = Laws.quiet_open(raw, b, most, octets, open, quiet)
  +small = quiet_small(raw, b, octets, quiet)
  %none : {Step.step.read.more(Step.Reading{Step.Head{raw}, Step.Heading{},
      most}, b, octets) == Step.Reading{Step.Head{raw ++ b}, Step.Heading{},
      most} : Step.Reading}
  %none : {Step.Reading{Step.step.wait.at(raw ++ b, Http.ask.open(_)),
      Step.step.gate.more(most, Step.Heading{}, Step.Head{raw}, b,
        Step.step.wait.at(raw ++ b, Http.ask.open(_)), octets), most}
    == Step.Reading{Step.Head{raw ++ b}, Step.Heading{}, most} : Step.Reading}
  %small : {Step.Reading{Step.Head{raw ++ b}, Step.step.gate.head(_), most}
    == Step.Reading{Step.Head{raw ++ b}, Step.Heading{}, most} : Step.Reading}
  {==}

def Laws.quiet_kept(raw, b, most):
  Equal.cong(String, Step.Stand, x => Step.Unended{x, most},
    Step.step.tail(Step.step.tail(raw) ++ b), Step.step.tail(raw ++ b),
    tail_app(raw, b))

def Laws.quiet_unasked(raw, b, most, octets, open, quiet):
  +none = Laws.quiet_open(raw, b, most, octets, open, quiet)
  %none : {Expect.expect.cut(Http.ask.open(_)) == False{} : Bool}
  {==}

def Laws.unended_read(raw, most):
  {==}

# a line's one piece is its text
law one_piece:
  for +s: String
  {Spec.wire.join([s]) == s : String}

def one_piece(s):
  PJoined.app_nil(s)

# what is kept of a waiting walk, read again, is where it stood
law line_again:
  for +rest: String
  for c: Http.Cut
  for +f: Nat
  for +cap: Nat
  for +most: Nat
  for text: Unit -> String
  {Step.step.stand.reading(Step.step.stand.line(rest, c, f, cap, most), text)
    == Step.Reading{Step.Body{Http.Walking{Http.Hold{1n+f, rest}}},
      Step.Open{cap}, most} : Step.Reading}

def line_again(rest, c, f, cap, most, text):
  match c:
    case Http.NoCut{}:
      %Equal.sym(String, Spec.wire.join([rest]), rest, one_piece(rest))
        : {Step.Reading{Step.Body{Http.Walking{Http.Hold{1n+f, _}}},
            Step.Open{cap}, most}
          == Step.Reading{Step.Body{Http.Walking{Http.Hold{1n+f, rest}}},
            Step.Open{cap}, most} : Step.Reading}
      {==}
    case Http.Cut{before, after}:
      %Equal.sym(String, Spec.wire.join([rest]), rest, one_piece(rest))
        : {Step.Reading{Step.Body{Http.Walking{Http.Hold{1n+f, _}}},
            Step.Open{cap}, most}
          == Step.Reading{Step.Body{Http.Walking{Http.Hold{1n+f, rest}}},
            Step.Open{cap}, most} : Step.Reading}
      {==}

def Laws.past_read(h, g, most, text):
  match h g:
    case Http.Walking{Http.Hold{1n+f, +rest}} Step.Open{cap}:
      line_again(rest, Http.divide(rest, "\r\n"), f, cap, most, text)
    case Http.Walking{Http.Hold{0n, rest}} g2:
      {==}
    case Http.Walking{Http.Hold{1n+f, rest}} Step.Heading{}:
      {==}
    case Http.Walking{Http.Hold{1n+f, rest}} Step.Shut{status}:
      {==}
    case Http.Walking{Http.Ended{}} g2:
      {==}
    case Http.Walking{Http.Owed{f, owed}} g2:
      {==}
    case Http.Walking{Http.Tail{f, left, rest}} g2:
      {==}
    case Http.Heads{fuel, asked, raw} g2:
      {==}
    case Http.Whole{} g2:
      {==}
    case Http.Never{} g2:
      {==}
    case Http.Count{n, have} g2:
      {==}

def Laws.past_heard(h, g, most, b, octets, none):
  match h g:
    case Http.Walking{Http.Hold{1n+f, rest}} Step.Open{cap}:
      M1.eq.bit.absurd(&2, {Step.step.stand.quiet(Step.step.stand(Step.Reading{
          Step.Body{Http.Walking{Http.Hold{1n+f, rest}}}, Step.Open{cap}, most}),
        b, octets) == False{} : Bool}, none)
    case Http.Walking{Http.Hold{0n, rest}} g2:
      {==}
    case Http.Walking{Http.Hold{1n+f, rest}} Step.Heading{}:
      {==}
    case Http.Walking{Http.Hold{1n+f, rest}} Step.Shut{status}:
      {==}
    case Http.Walking{Http.Ended{}} g2:
      {==}
    case Http.Walking{Http.Owed{f, owed}} g2:
      {==}
    case Http.Walking{Http.Tail{f, left, rest}} g2:
      {==}
    case Http.Heads{fuel, asked, raw} g2:
      {==}
    case Http.Whole{} g2:
      {==}
    case Http.Never{} g2:
      {==}
    case Http.Count{n, have} g2:
      {==}

def Laws.long_heard(raw, most, b, octets, big):
  %Equal.sym(Bool, Nat.is_lt(octets, 65536n), False{}, big)
    : {Bool.and(_, Step.step.unbroken(Http.divide(Step.step.tail(raw) ++ b,
      "\r\n\r\n"))) == False{} : Bool}
  {==}

law line_most:
  for c: Http.Cut
  for +rest: String
  for +f: Nat
  for +cap: Nat
  for +most: Nat
  {Step.step.stand.most(Step.step.stand.line(rest, c, f, cap, most)) == most
    : Nat}

def line_most(c, rest, f, cap, most):
  match c:
    case Http.NoCut{}:
      {==}
    case Http.Cut{before, after}:
      {==}

# whatever the walk and the gate, the limit is kept
law body_most:
  for h: Http.Hear
  for g: Step.Gate
  for +most: Nat
  {Step.step.stand.most(Step.step.stand.body(h, g, most)) == most : Nat}

def body_most(h, g, most):
  match h g:
    case Http.Walking{Http.Hold{1n+f, +rest}} Step.Open{cap}:
      line_most(Http.divide(rest, "\r\n"), rest, f, cap, most)
    case Http.Walking{Http.Hold{0n, rest}} g2:
      {==}
    case Http.Walking{Http.Hold{1n+f, rest}} Step.Heading{}:
      {==}
    case Http.Walking{Http.Hold{1n+f, rest}} Step.Shut{status}:
      {==}
    case Http.Walking{Http.Ended{}} g2:
      {==}
    case Http.Walking{Http.Owed{f, owed}} g2:
      {==}
    case Http.Walking{Http.Tail{f, left, rest}} g2:
      {==}
    case Http.Heads{fuel, asked, raw} g2:
      {==}
    case Http.Whole{} g2:
      {==}
    case Http.Never{} g2:
      {==}
    case Http.Count{n, have} g2:
      {==}

def Laws.most_kept(r):
  match r:
    case Step.Reading{wait, gate, most}:
      match wait:
        case Step.Head{raw}:
          match gate:
            case Step.Heading{}:
              {==}
            case Step.Open{cap}:
              {==}
            case Step.Shut{status}:
              {==}
        case Step.Body{h}:
          body_most(h, gate, most)
