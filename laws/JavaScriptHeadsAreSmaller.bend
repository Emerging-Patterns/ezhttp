# A JavaScript build walks a request's text with calls that use up its stack:
# with Bun's default stack a request line of about 9750 octets, or a head of
# about 17800, ends the server. Such a build refuses a request line of more
# than 4096 octets with 414 and a head of more than 8192 with 431, about half
# of those. A C build refuses neither; its limit is 65536 octets
# (laws/OversizedHeadsAreRefused.bend). Which build it is comes from foreign
# code (src/limit.bend).
import Base
import ../src/step.bend as Step

# LAW: a build that is not narrow refuses a head for neither size
law wide_refuses_none:
  for head: Nat
  for line: Nat
  {Step.step.narrow(False{}, head, line) == None{} : Maybe<&2, U32>}

# LAW: a narrow one answers 431 to a head over 8192 octets
law head_over:
  for +head: Nat
  for line: Nat
  for over: {True{} == Nat.is_lt(8192n, head) : Bool}
  {Step.step.narrow(True{}, head, line) == Some{431} : Maybe<&2, U32>}

# LAW: and 414 to a request line over 4096 in a head that is not
law line_over:
  for +head: Nat
  for +line: Nat
  for fits: {False{} == Nat.is_lt(8192n, head) : Bool}
  for over: {True{} == Nat.is_lt(4096n, line) : Bool}
  {Step.step.narrow(True{}, head, line) == Some{414} : Maybe<&2, U32>}

# LAW: and takes a head that is over neither
law within:
  for +head: Nat
  for +line: Nat
  for fits: {False{} == Nat.is_lt(8192n, head) : Bool}
  for short: {False{} == Nat.is_lt(4096n, line) : Bool}
  {Step.step.narrow(True{}, head, line) == None{} : Maybe<&2, U32>}
