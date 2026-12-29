# the number a text of decimal digits writes
import Base
import ../../src/http.bend as Http

# whether every character is a digit
def all(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{h, t}:
      Bool.and(U32.is_lt(Http.digits.val(h), 10), all(t))

# whether a text is a number of the length that is read: one or more digits,
# at most 13 of them after its leading zeros
def number(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{+h, +t}:
      Bool.and(all(SCon{h, t}),
        Nat.is_le(String.length(Http.zeros.bare(SCon{h, t})), 13n))

# the number the digits write after `acc`: ten times what is read so far, and
# the digit
def value(s: String, +acc: Nat) -> Nat:
  match s:
    case SNil{}:
      acc
    case SCon{h, t}:
      value(t, Nat.add(Nat.mul(acc, 10n), U32.to_nat(Http.digits.val(h))))
