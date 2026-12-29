# proofs of laws/ClientsGetBoundedTime.bend
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../laws/ClientsGetBoundedTime.bend as Laws
import ../laws/OneOctetPerChar.bend as L1
import ./lemmas/OctetLength.bend as M1
import ./lemmas/NatOrder.bend as Order
import ./lemmas/TimeLeft.bend as Left

# --- the deadline of a receive ---

def Laws.recv_left(longest, w, octets, spent, left, e, f):
  +l = Nat.sub(1n+Nat.add(w, Nat.add(octets, octets)), spent)
  +g : {1n+left == l : Nat} =
    Equal.trans(Nat, 1n+left, Nat.sub(Nat.add(spent, 1n+left), spent), l,
      Equal.sym(Nat, Nat.sub(Nat.add(spent, 1n+left), spent), 1n+left,
        Order.sub_add(spent, 1n+left)),
      Equal.cong(Nat, Nat, x => Nat.sub(x, spent), Nat.add(spent, 1n+left),
        1n+Nat.add(w, Nat.add(octets, octets)),
        Equal.sym(Nat, 1n+Nat.add(w, Nat.add(octets, octets)),
          Nat.add(spent, 1n+left), e)))
  %g : {Step.step.within(longest, _, Nat.is_lt(longest, _)) == 1n+left : Nat}
  Left.within_left(longest, left, f)

def Laws.recv_silent(longest, w, f):
  Laws.recv_left(longest, w, 0n, 0n, w, Order.add_zero(1n+w), f)

def Laws.recv_over(longest, w, octets, more):
  +a : Nat = 1n+Nat.add(w, Nat.add(octets, octets))
  +g : {0n == Nat.sub(a, Nat.add(a, more)) : Nat} =
    Equal.sym(Nat, Nat.sub(a, Nat.add(a, more)), 0n, Left.sub_over(a, more))
  %g : {Step.step.within(longest, _, Nat.is_lt(longest, _)) == 1n : Nat}
  {==}

def Laws.recv_bounded(most, w, spent, octets):
  +left = Nat.sub(1n+Nat.add(w, Nat.add(octets, octets)), spent)
  Left.within_some(most, left, Nat.is_lt(1n+most, left))

def Laws.recv_longest(most, wait, spent, octets):
  match wait:
    case 0n:
      {==}
    case 1n+w:
      +left = Nat.sub(1n+Nat.add(w, Nat.add(octets, octets)), spent)
      Left.within_longest(most, left, Nat.is_lt(1n+most, left), {==})

def Laws.recv_unlimited(_longest, _spent, _octets):
  {==}

# --- the time of one request ---

def Laws.time_ms(longest, wait, since, spent, octets):
  Equal.cong(Nat, Nat, x => Step.step.recv.ms(longest, wait, x, octets),
    Nat.sub(Nat.add(since, spent), since), spent, Order.sub_add(since, spent))

def Laws.time_more(wait, since, octets, text):
  Equal.cong(Nat, Step.Time, x => Step.Time{wait, since, Nat.add(x, octets)},
    Http.octs.len(text), String.length(text), L1.octs_len(text))

# --- the deadline of a send ---

def Laws.send_ms(_longest, _w, _octets):
  {==}

def Laws.send_unlimited(_longest, _octets):
  {==}

def Laws.piece_fits(most, left):
  match most left:
    case 0n 0n:
      {==}
    case 0n 1n+_l:
      {==}
    case 1n+_m 0n:
      {==}
    case 1n+m 1n+l:
      Laws.piece_fits(m, l)

def Laws.piece_some(_most, _left):
  {==}

def Laws.piece_rest(most, left):
  match most left:
    case 0n 0n:
      {==}
    case 0n 1n+_l:
      {==}
    case 1n+_m 0n:
      {==}
    case 1n+m 1n+l:
      Equal.cong(Nat, Nat, x => 1n+x,
        Nat.add(Step.step.piece(m, l), Step.step.piece.rest(m, l)), l,
        Laws.piece_rest(m, l))

# --- when the time is over ---

def Laws.late_answered(_wait, _since, _octets, _why):
  {==}

# a failure of a client that sent nothing, whatever its code
law silent:
  for late: Bool
  for why: String
  {Step.step.heard.of(why, Bool.and(late, False{}))
    == Step.Failed{"ezhttp: read: " ++ why} : Step.Heard}

def silent(late, why):
  match late:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.silent_closed(code, _wait, _since, why):
  silent(U32.is_eq(code, 110), why)

def Laws.failed_closed(_code, e, why, t):
  %e : {Step.step.heard.of(why, Bool.and(_, Step.step.time.any(t)))
    == Step.Failed{"ezhttp: read: " ++ why} : Step.Heard}
  {==}
