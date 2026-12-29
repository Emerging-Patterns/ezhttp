# For every text, the reader of Content-Length and max-age (`digits.read`)
# reads it as the number it writes exactly when it is one or more decimal
# digits, at most 13 of them after its leading zeros, and otherwise reads
# nothing (RFC 9110 §8.6: Content-Length = 1*DIGIT, which a recipient must
# expect to be large; RFC 9111 §1.2.2 for max-age). 13 digits are 9 TiB. The
# reader adds one digit more before it refuses a longer number, and no 14
# digits pass 2^48 - 1, past which Bend's runtime ends the process.
#
# also rests on: laws/ContentLengthReadsDecimal.bend,
# laws/ContentLengthRejectsJunk.bend
import Base
import ../src/http.bend as Http
import ./defs/Decimal.bend as Dec

# LAW (RFC 9110 §8.6): a number of at most 13 digits is read as its value
law read_number:
  for +s: String
  for e: {True{} == Dec.number(s) : Bool}
  {Http.digits.read(s) == Some{Dec.value(s, 0n)} : Maybe<&2, Nat>}

# LAW (RFC 9110 §8.6): anything else is not read
law read_other:
  for +s: String
  for e: {False{} == Dec.number(s) : Bool}
  {Http.digits.read(s) == None{} : Maybe<&2, Nat>}
