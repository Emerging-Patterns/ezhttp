# proofs of laws/BlankLineBeforeRequest.bend
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../laws/BlankLineBeforeRequest.bend as Laws
import ./lemmas/CutBackTogether.bend as Cut
import ./lemmas/LoopsAreWalks.bend as L

# a head starts with a blank line only when the text it was cut from does
law head_clear.at:
  for x: Char
  for t: String
  for c: Bool
  {String.starts_with.go.if("\n", "", c) == False{} : Bool}

def head_clear.at(x, t, c):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# what is after a text's first two characters doesn't matter to that
law head_clear.second:
  for u: String
  for v: String
  for c: Bool
  {String.starts_with.go.if("", u, c) == String.starts_with.go.if("", v, c)
    : Bool}

def head_clear.second(u, v, c):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

law head_clear.first:
  for y: Char
  for u: String
  for v: String
  for c: Bool
  {String.starts_with.go.if("\n", SCon{y, u}, c)
    == String.starts_with.go.if("\n", SCon{y, v}, c) : Bool}

def head_clear.first(y, u, v, c):
  match c:
    case True{}:
      head_clear.second(u, v, Char.is_eq(y, '\n'))
    case False{}:
      {==}

law head_clear:
  for +before: String
  for +after: String
  for +raw: String
  for w: {before ++ ("\r\n\r\n" ++ after) == raw : String}
  for e: {String.starts_with(raw, "\r\n") == False{} : Bool}
  {String.starts_with(before, "\r\n") == False{} : Bool}

def head_clear(before, after, raw, w, e):
  match before:
    case SNil{}:
      {==}
    case SCon{+x, +t}:
      match t:
        case SNil{}:
          head_clear.at(x, "", Char.is_eq(x, '\r'))
        case SCon{+y, +u}:
          +all = SCon{x, SCon{y, u}} ++ ("\r\n\r\n" ++ after)
          Equal.trans(Bool, String.starts_with(SCon{x, SCon{y, u}}, "\r\n"),
            String.starts_with(all, "\r\n"), False{},
            head_clear.first(y, u, u ++ ("\r\n\r\n" ++ after),
              Char.is_eq(x, '\r')),
            Equal.trans(Bool, String.starts_with(all, "\r\n"),
              String.starts_with(raw, "\r\n"), False{},
              Equal.cong(String, Bool, s => String.starts_with(s, "\r\n"),
                all, raw, w), e))

law drop_none:
  for s: String
  {String.drop(s, 0n) == s : String}

def drop_none(s):
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

# the cut of a text with a blank line before it, from the text's own
law open_same:
  for +raw: String
  for c: Http.Cut
  for +ec: {c == Http.divide(raw, "\r\n\r\n") : Http.Cut}
  for +e: {String.starts_with(raw, "\r\n") == False{} : Bool}
  {Http.ask.open(Http.divide.push('\r', Http.divide.push('\n', c)))
    == Http.ask.open(c) : Http.Cut}

def open_same(raw, c, ec, e):
  match c:
    case Http.NoCut{}:
      {==}
    case Http.Cut{+before, +after}:
      Equal.trans(Http.Cut, Http.Cut{String.drop(before, 0n), after},
        Http.Cut{before, after}, Http.Cut{Http.head.open(before), after},
        Equal.cong(String, Http.Cut, b => Http.Cut{b, after},
          String.drop(before, 0n), before, drop_none(before)),
        Equal.sym(Http.Cut, Http.Cut{Http.head.open(before), after},
          Http.Cut{before, after},
          Equal.cong(Bool, Http.Cut,
            b => Http.Cut{Http.head.open.step(b, before), after},
            String.starts_with(before, "\r\n"), False{},
            head_clear(before, after, raw,
              Cut.whole(raw, "\r\n\r\n", before, after, ec), e))))

def Laws.blank_passed(raw, e):
  +c = Http.divide.go(raw, "\r\n\r\n", 4n)
  %L.walk("\r\n" ++ raw, "\r\n\r\n")
    : {Step.step.asked.cut(Http.ask.open(_)) == Step.step.asked(raw)
      : Step.Heard}
  %L.walk(raw, "\r\n\r\n")
    : {Step.step.asked.cut(Http.ask.open(Http.divide.go("\r\n" ++ raw,
      "\r\n\r\n", 4n))) == Step.step.asked.cut(Http.ask.open(_))
      : Step.Heard}
  Equal.trans(Step.Heard,
    Step.step.asked.cut(Http.ask.open(Http.divide.go("\r\n" ++ raw,
      "\r\n\r\n", 4n))),
    Step.step.asked.cut(Http.ask.open(Http.divide.push('\r',
      Http.divide.push('\n', c)))),
    Step.step.asked.cut(Http.ask.open(c)),
    Equal.cong(Bool, Step.Heard, b => Step.step.asked.cut(Http.ask.open(
      Http.divide.step(b, '\r', SCon{'\n', raw}, 4n,
        _u => Http.divide.go(SCon{'\n', raw}, "\r\n\r\n", 4n)))),
      String.starts_with(raw, "\r\n"), False{}, e),
    Equal.cong(Http.Cut, Step.Heard, x => Step.step.asked.cut(x),
      Http.ask.open(Http.divide.push('\r', Http.divide.push('\n', c))),
      Http.ask.open(c), open_same(raw, c,
        L.walk(raw, "\r\n\r\n"), e)))

def Laws.two_refused(raw):
  {==}
