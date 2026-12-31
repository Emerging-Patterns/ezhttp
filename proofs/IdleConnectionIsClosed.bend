# proofs of laws/IdleConnectionIsClosed.bend
import Base
import ../src/step.bend as Step
import ../laws/IdleConnectionIsClosed.bend as Laws
import ./lemmas/NatOrder.bend as M3

law sub_past:
  for a: Nat
  for +b: Nat
  {Nat.sub(a, Nat.add(a, b)) == 0n : Nat}

def sub_past(a, b):
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+p:
          {==}
    case 1n+p:
      sub_past(p, b)

law min_zero:
  for a: Nat
  {Nat.min(a, 0n) == 0n : Nat}

def min_zero(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

law min_left:
  for a: Nat
  for b: Nat
  {Nat.is_lt(a, Nat.min(a, b)) == False{} : Bool}

def min_left(a, b):
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      min_left(p, q)

law min_right:
  for a: Nat
  for b: Nat
  {Nat.is_lt(b, Nat.min(a, b)) == False{} : Bool}

def min_right(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      min_right(p, q)

# --- the deadline ---

def Laws.idle_over(most, look, asks, more):
  match asks:
    case False{}:
      sub_past(most, more)
    case True{}:
      Equal.trans(Nat, Nat.min(look, Nat.sub(most, Nat.add(most, more))),
        Nat.min(look, 0n), 0n,
        Equal.cong(Nat, Nat, x => Nat.min(look, x),
          Nat.sub(most, Nat.add(most, more)), 0n, sub_past(most, more)),
        min_zero(look))

def Laws.idle_waits(spent, left, look, asks):
  match asks:
    case False{}:
      %Equal.sym(Nat, Nat.sub(Nat.add(spent, 1n+left), spent), 1n+left,
        M3.sub_add(spent, 1n+left)) : {Nat.is_eq(_, 0n) == False{} : Bool}
      {==}
    case True{}:
      %Equal.sym(Nat, Nat.sub(Nat.add(spent, 1n+left), spent), 1n+left,
        M3.sub_add(spent, 1n+left))
        : {Nat.is_eq(Nat.min(1n+look, _), 0n) == False{} : Bool}
      {==}

def Laws.idle_within(spent, left, look, asks):
  match asks:
    case False{}:
      %Equal.sym(Nat, Nat.sub(Nat.add(spent, left), spent), left,
        M3.sub_add(spent, left)) : {Nat.is_lt(left, _) == False{} : Bool}
      M3.lt_self(left)
    case True{}:
      %Equal.sym(Nat, Nat.sub(Nat.add(spent, left), spent), left,
        M3.sub_add(spent, left))
        : {Nat.is_lt(left, Nat.min(look, _)) == False{} : Bool}
      min_right(look, left)

def Laws.idle_looks(most, look, spent):
  min_left(look, Nat.sub(most, spent))

def Laws.idle_whole(most, look):
  match most:
    case 0n:
      {==}
    case 1n+p:
      {==}

# --- the time a serve is given ---

def Laws.named_time(pool, ms):
  match pool:
    case Step.Pool{slots, limited, done, tracked, wait, open, most, idle}:
      {==}

def Laws.time_taken(ms, e):
  %e : {Bool.pick(U32, _, ms, 2147483647) == ms : U32}
  {==}

def Laws.time_cut(ms, e):
  %e : {Bool.pick(U32, _, ms, 2147483647) == 2147483647 : U32}
  {==}

def Laws.time_only(pool, ms):
  match pool:
    case Step.Pool{slots, limited, done, tracked, wait, open, most, idle}:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))

def Laws.none_kept(leaves):
  {==}

def Laws.some_kept(less, leaves):
  {==}

# --- the receive ---

def Laws.woke_still(why):
  {==}

def Laws.woke_failed(code, why, e):
  %e : {Step.step.woke.late(_) == Step.Gone{} : Step.Woke}
  {==}

def Laws.woke_closed(text, e):
  %e : {Step.step.woke.text(text, _) == Step.Gone{} : Step.Woke}
  {==}

def Laws.woke_begun(h, t):
  {==}
