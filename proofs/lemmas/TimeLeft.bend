# what is left of a time, held within 1 and the longest deadline
import Base
import ../../src/step.bend as Step
import ./NatOrder.bend as Order

# nothing is left of a time once all of it and more has gone
law sub_over:
  for a: Nat
  for +more: Nat
  {Nat.sub(a, Nat.add(a, more)) == 0n : Nat}

def sub_over(a, more):
  match a:
    case 0n:
      {==}
    case 1n+p:
      sub_over(p, more)

# a deadline that is not over the longest one is the time left
law within_left:
  for longest: Nat
  for +l: Nat
  for f: {Nat.is_lt(longest, 1n+l) == False{} : Bool}
  {Step.step.within(longest, 1n+l, Nat.is_lt(longest, 1n+l)) == 1n+l : Nat}

def within_left(longest, l, f):
  %f : {Step.step.within(longest, 1n+l, Nat.is_lt(longest, 1n+l))
    == Step.step.within(longest, 1n+l, _) : Nat}
  {==}

# a deadline is never 0
law within_some:
  for most: Nat
  for left: Nat
  for far: Bool
  {Nat.is_eq(Step.step.within(1n+most, left, far), 0n) == False{} : Bool}

def within_some(most, left, far):
  match left far:
    case 0n _:
      {==}
    case 1n+l True{}:
      {==}
    case 1n+l False{}:
      {==}

# a deadline is never over the longest one, `far` saying whether the time left
# is
law within_longest:
  for +most: Nat
  for left: Nat
  for far: Bool
  for e: {Nat.is_lt(1n+most, left) == far : Bool}
  {Nat.is_lt(1n+most, Step.step.within(1n+most, left, far)) == False{} : Bool}

def within_longest(most, left, far, e):
  match left far:
    case 0n _:
      Order.lt_zero(most)
    case 1n+l True{}:
      Order.lt_self(most)
    case 1n+l False{}:
      e
