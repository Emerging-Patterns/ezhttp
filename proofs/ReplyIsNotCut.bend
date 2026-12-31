# proofs of laws/ReplyIsNotCut.bend
import Base
import ../laws/ReplyIsNotCut.bend as Laws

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

def Laws.done_as_asked(old, method, target, headers, body):
  {==}

def Laws.done_by_fields(old, method, target, headers, body):
  {==}

def Laws.lingers_unless_quiet(done, short, waits):
  {==}

def Laws.short_at_an_end(body):
  {==}

def Laws.not_looked_at_going_on(old, left, body):
  {==}

def Laws.each_wait(spent):
  min_left(1000n, Nat.sub(5000n, spent))

def Laws.no_later(spent):
  min_right(1000n, Nat.sub(5000n, spent))

def Laws.over(more):
  match more:
    case 0n:
      {==}
    case 1n+p:
      {==}
