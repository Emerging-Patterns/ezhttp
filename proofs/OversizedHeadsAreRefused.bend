# proofs of laws/OversizedHeadsAreRefused.bend
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../laws/OversizedHeadsAreRefused.bend as Laws

# --- the head ---

def Laws.head_open(most, raw, e):
  %e : {Step.step.over.cut(most, raw, _)
    == Step.step.refuse.when(Http.octs.has(raw, 65536n)) : Maybe<&2, U32>}
  {==}

def Laws.head_long(most, raw, before, after, e, long):
  %e : {Step.step.over.cut(most, raw, _) == Some{431} : Maybe<&2, U32>}
  %Equal.sym(Bool, Nat.is_lt(65532n, String.length(before)), True{}, long)
    : {Step.step.over.ended(most, _, before, after) == Some{431}
    : Maybe<&2, U32>}
  {==}

def Laws.head_fits(most, raw, before, after, e, fits):
  %e : {Step.step.over.cut(most, raw, _)
    == Step.step.over.body(most, Step.step.frame.lined(Http.head.open(before),
      String.lines(Http.head.open(before))), after) : Maybe<&2, U32>}
  %Equal.sym(Bool, Nat.is_lt(65532n, String.length(before)), False{}, fits)
    : {Step.step.over.ended(most, _, before, after)
      == Step.step.over.body(most, Step.step.frame.lined(Http.head.open(before),
        String.lines(Http.head.open(before))), after) : Maybe<&2, U32>}
  {==}

def Laws.unframed_fits(_after, _n):
  ({==}, {==})

# with nothing over a limit, a body is refused only for a line
law lines_only:
  for long: Bool
  {Step.step.over.framing(long, False{}) == Step.step.refuse.when(long)
    : Maybe<&2, U32>}

def lines_only(long):
  match long:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.chunked_lines(after):
  lines_only(Step.step.lines.long(String.length(after), after))

# --- the lines of a chunked body's framing ---

def Laws.line_open(f, rest, e):
  %e : {Step.step.lines.at(rest, _, s => Step.step.lines.long(f, s))
    == Http.octs.has(rest, 65536n) : Bool}
  {==}

def Laws.line_long(f, rest, before, after, e, long):
  %e : {Step.step.lines.at(rest, _, s => Step.step.lines.long(f, s))
    == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(65534n, String.length(before)), True{}, long)
    : {Step.step.lines.head(rest, before, after, _,
    s => Step.step.lines.long(f, s)) == True{} : Bool}
  {==}

def Laws.trailer_long(_head, _rest, _before, _after):
  ({==}, {==})

# --- what is answered, and read ---

def Laws.refused_answered(most, raw, octets, status, big, e):
  %Equal.sym(Bool, Step.step.quiet(most, octets), False{}, big)
    : {Step.step.asked.sized(most, raw, _)
    == Step.Refused{Step.step.refuse.reply(status)} : Step.Heard}
  %e : {Step.step.asked.judged(_, raw)
    == Step.Refused{Step.step.refuse.reply(status)} : Step.Heard}
  {==}

def Laws.refused_reply(status, e):
  %e : {Http.Reply{status, [], Step.step.refuse.why(_)}
    == Http.Reply{status, [], "the request head is over 65536 octets"}
    : Http.Reply}
  {==}

# a text that is not refused is read as before, judged or not
law within.at:
  for +most: Nat
  for +raw: String
  for small: Bool
  for e: {None{} == Step.step.refusal(most, raw) : Maybe<&2, U32>}
  {Step.step.asked.sized(most, raw, small) == Step.step.asked(raw)
    : Step.Heard}

def within.at(most, raw, small, e):
  match small:
    case True{}:
      {==}
    case False{}:
      %e : {Step.step.asked.judged(_, raw) == Step.step.asked(raw)
        : Step.Heard}
      {==}

def Laws.within_read(most, raw, octets, e):
  within.at(most, raw, Step.step.quiet(most, octets), e)

def Laws.small_read(raw, octets, small):
  %Equal.sym(Bool, Nat.is_lt(octets, 65536n), True{}, small)
    : {Step.step.asked.sized(0n, raw, _) == Step.step.asked(raw) : Step.Heard}
  {==}

# --- when the server stops receiving ---

def Laws.open_stops(_most, _raw, _before, _text, _head, octets, big):
  %Equal.sym(Bool, Nat.is_lt(octets, 65536n), False{}, big)
    : {Step.step.gate.head(_) == Step.Shut{431} : Step.Gate}
  {==}

def Laws.open_waits(_most, _before, _text, _head, octets, small):
  %Equal.sym(Bool, Nat.is_lt(octets, 65536n), True{}, small)
    : {Step.step.gate.head(_) == Step.Heading{} : Step.Gate}
  {==}

def Laws.ended_judged(raw, text, _h, octets, big):
  %Equal.sym(Bool, Nat.is_lt(octets, 65536n), False{}, big)
    : {Step.step.gate.ended(0n, raw ++ text, _)
    == Step.step.gate.judged(Step.step.refusal(0n, raw ++ text), 0n)
    : Step.Gate}
  {==}

def Laws.judged(_status, _cap):
  ({==}, {==})

def Laws.line_stops(_most, _before, _text, _fuel, rest, _octets, long):
  %Equal.sym(Bool, Http.octs.has(rest, 65536n), True{}, long)
    : {Step.step.gate.body(False{}, _, 0n) == Step.Shut{431} : Step.Gate}
  {==}

def Laws.shut_stays(_most, _before, _text, _w, _status, _octets):
  {==}

def Laws.stops(_w, _g, _most):
  {==}

def Laws.waits_same(_w, _g, _text, _octets, _most):
  {==}

def Laws.refused_no_continue(_w, _status, _asks, _most):
  {==}

def Laws.linger_ms(_spent):
  {==}
