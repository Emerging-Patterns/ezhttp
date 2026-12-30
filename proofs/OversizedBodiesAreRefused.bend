# proofs of laws/OversizedBodiesAreRefused.bend
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../laws/OversizedBodiesAreRefused.bend as Laws

def Laws.no_limit(_n):
  {==}

def Laws.over_limit(_m, _n):
  {==}

def Laws.sized_body(_most, _n, _after):
  ({==}, ({==}, {==}))

def Laws.chunked_judged(_m, _after):
  {==}

def Laws.framing(_unended):
  ({==}, {==})

def Laws.unended_fits(m, after, within, e):
  %e : {Step.step.unended.more(_, within) == False{} : Bool}
  {==}

def Laws.unended_over(m, after, within, e):
  %e : {Step.step.unended.more(_, within) == Bool.not(Step.step.ended(within))
    : Bool}
  {==}

def Laws.refused_reply(status, e):
  %e : {Http.Reply{status, [], Step.step.refuse.why(_)}
    == Http.Reply{status, [], "the request body is over the server's limit"}
    : Http.Reply}
  {==}

def Laws.judged(_m, _raw, _octets):
  {==}

def Laws.cap_of_head(_m, _before, _after):
  {==}

def Laws.ended_judged(_m, _raw, _text, _h, _octets):
  {==}

def Laws.over_stops(_most, cap, _before, _text, w, octets, open, big):
  %Equal.sym(Bool, Step.step.wait.done(w), False{}, open)
    : {Step.step.gate.open(cap, w, octets, _) == Step.Shut{413} : Step.Gate}
  %Equal.sym(Bool, Step.step.large(cap, octets), True{}, big)
    : {Step.step.gate.body(_, Step.step.wait.long(w), cap) == Step.Shut{413}
      : Step.Gate}
  {==}

# whether it is all there or not, such a request goes on
law open_within:
  for +cap: Nat
  for +w: Step.Wait
  for +octets: Nat
  for done: Bool
  for small: {Step.step.large(cap, octets) == False{} : Bool}
  for short: {Step.step.wait.long(w) == False{} : Bool}
  {Step.step.gate.open(cap, w, octets, done) == Step.Open{cap} : Step.Gate}

def open_within(cap, w, octets, done, small, short):
  match done:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Step.step.large(cap, octets), False{}, small)
        : {Step.step.gate.body(_, Step.step.wait.long(w), cap) == Step.Open{cap}
          : Step.Gate}
      %Equal.sym(Bool, Step.step.wait.long(w), False{}, short)
        : {Step.step.gate.body(False{}, _, cap) == Step.Open{cap} : Step.Gate}
      {==}

def Laws.within_goes_on(_most, cap, _before, _text, w, octets, small, short):
  +done = Step.step.wait.done(w)
  open_within(cap, w, octets, done, small, short)

def Laws.whole_judged(_most, cap, _before, _text, w, octets, all):
  %Equal.sym(Bool, Step.step.wait.done(w), True{}, all)
    : {Step.step.gate.open(cap, w, octets, _) == Step.Open{cap} : Step.Gate}
  {==}

def Laws.limit_kept(_w, _g, _most, _text, _octets):
  {==}

def Laws.pool_most(_slots, _max, _done, _tracked, _wait, _open, _most):
  ({==}, {==})

def Laws.alone_most(_open, _wait):
  {==}
