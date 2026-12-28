# facts about src/safe.bend's checks: a step or a conjunction that fails, or
# that passed
import Base
import ../../src/safe.bend as Safe
import ./BaseEqualities.bend as M1

# a check whose rest fails fails, whatever this character is
def step_false(
  x: Bool,
  r: Bool,
  e: {r == False{} : Bool}
) -> {Safe.all.step(x, _u => r) == False{} : Bool}:
  match x:
    case True{}:
      e
    case False{}:
      {==}

# a check that passed passed this character
def step_left(
  x: Bool,
  r: Bool,
  e: {Safe.all.step(x, _u => r) == True{} : Bool}
) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      e

# a check that passed passed the rest
def step_right(
  x: Bool,
  r: Bool,
  e: {Safe.all.step(x, _u => r) == True{} : Bool}
) -> {r == True{} : Bool}:
  match x:
    case True{}:
      e
    case False{}:
      M1.eq.bit.absurd(&2, {r == True{} : Bool}, e)

# a conjunction whose second part is false is false
def and_false(
  x: Bool,
  y: Bool,
  e: {y == False{} : Bool}
) -> {Bool.and(x, y) == False{} : Bool}:
  match x:
    case True{}:
      e
    case False{}:
      {==}
