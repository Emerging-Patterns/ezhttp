# the number hexadecimal digits write
import Base

# the number written by the digits read so far, `acc`, and then k digits F:
# the largest that k more digits can make of it
def tops(k: Nat, acc: Nat) -> Nat:
  match k:
    case 0n:
      acc
    case 1n+p:
      tops(p, Nat.add(Nat.mul(acc, 16n), 15n))
