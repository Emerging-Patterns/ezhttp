# A kept connection carries another request only to the server it was made
# to: two origins are the same (`keep.same`) exactly when both are over TLS
# or both are not, and their hosts and ports are equal. So a request, with
# whatever credentials it carries, never goes to another host, to another
# port, or in the clear over a connection made for another. Hosts are
# compared as written: two spellings of one name are two servers here, which
# costs a new connection and nothing else.
import Base
import ../src/keep.bend as Keep

# LAW: two origins that read as the same are one origin
law same_is_one:
  for a: Keep.Origin
  for b: Keep.Origin
  for +e: {Keep.keep.same(a, b) == True{} : Bool}
  {a == b : Keep.Origin}

# LAW: an origin reads as the same as itself
law one_is_same:
  for +a: Keep.Origin
  {Keep.keep.same(a, a) == True{} : Bool}
