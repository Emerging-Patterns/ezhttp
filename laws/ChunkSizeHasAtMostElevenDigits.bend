# For every chunk-size line, the size is accepted (`hex.well`) exactly when it
# is one or more hexadecimal digits, at most 11 of them after its leading
# zeros; any other is refused (laws/NonHexChunkSizeTorn.bend). For every line
# and k, a size of at most k digits after its leading zeros reads (`hexlen`)
# as at most the number k digits F write, so an accepted one is at most 2^44
# - 1, about 16 TiB. RFC 9112 §7.1 asks a recipient to expect sizes no
# integer of its own holds. Bend's runtime ends the process on a number past
# 2^48 - 1, so without this bound one chunk-size line would stop a client, or
# a server with every connection it holds. Leading zeros are not counted, as
# a sender may write any number of them, and do not change the size.
import Base
import ../src/http.bend as Http
import ./defs/HexDigits.bend as Hex

# LAW (RFC 9112 §7.1): a size is accepted exactly when it is hex digits, at
# most 11 after its leading zeros
law size_accepted:
  for +token: String
  {Http.hex.well(token) == Bool.and(Http.hex.digits(token),
    Nat.is_le(String.length(Http.zeros.bare(token)), 11n)) : Bool}

# LAW (RFC 9112 §7.1): a size of at most k digits after its leading zeros is
# at most k digits F
law size_bounded:
  for +before: String
  for k: Nat
  for e: {True{} == Nat.is_le(String.length(Http.zeros.bare(
    Http.chunks.token(before))), k) : Bool}
  {Nat.is_le(Http.hexlen(before), Hex.tops(k, 0n)) == True{} : Bool}

# LAW (RFC 9112 §7.1): a leading zero does not change the size
law size_zeros:
  for +token: String
  {Http.hex.go(SCon{'0', token}, 0n) == Http.hex.go(token, 0n) : Nat}

# LAW: a leading zero is not one of the digits counted
law size_zeros_bare:
  for +token: String
  {Http.zeros.bare(SCon{'0', token}) == Http.zeros.bare(token) : String}
