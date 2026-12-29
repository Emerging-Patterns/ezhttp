# the characters a Host value is made of (RFC 3986 §3.2.2)
import Base

# the ones a name is made of as they are: unreserved and sub-delims
def name() -> String:
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._~!$&'()*+,;="

# all of them: those, `%` and `:`, and the brackets of an IPv6 address
def any() -> String:
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._~!$&'()*+,;=%:[]"

# the ones an IPv6 address is made of
def six() -> String:
  "0123456789abcdefABCDEF:."

# a port's
def digits() -> String:
  "0123456789"

# the ones that follow a `%`, two of them
def hex() -> String:
  "0123456789abcdefABCDEF"
