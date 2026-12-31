# ezhttp/src/limit: whether this build takes only the smaller heads. The
# JavaScript build walks a request's or a response's text with calls that use up its
# stack, and a head of under 18000 octets ends the program; `step.narrow`
# (src/step.bend) is what it is held to.
#
# Trusted, not proved: `limit.narrow` gives back 0, the number it is given,
# in the C build and 1 in the JavaScript build. It is foreign C and JS
# (`limit.c`, `limit.js`) which no law reaches.
import Base

# whether this build takes only the smaller sizes: given 0, 0 or 1
def limit.narrow(zero: U32) -> IO(U32):
  import "./limit.c"
  import "./limit.js"
