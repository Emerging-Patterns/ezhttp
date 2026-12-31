# Trusted, not proved: `socket.waits` says whether octets the peer sent are
# there to be received, taking none of them. `socket.shut` ends the sending
# side of a connected socket, so that the peer reads the end of what was sent,
# and gives the same socket back, open to receive, whether or not the system
# took it. Both are foreign C and JS (`shut.c`, `shut.js`), one `recv` that
# looks and one `shutdown`, which no law reaches.
import Base

# the socket back, and whether octets of the peer's wait on it
def socket.waits(sock: Socket) -> IO(Socket & Bool):
  import "./shut.c"
  import "./shut.js"

# a connected socket that will send no more
def socket.shut(sock: Socket) -> IO(Socket):
  import "./shut.c"
  import "./shut.js"
