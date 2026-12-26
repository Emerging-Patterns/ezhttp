# ezhttp/src/nodelay: a socket told to send at once. By default TCP holds a
# small send back while an earlier one is unacknowledged (Nagle's algorithm),
# in case more follows. The client and the server hand over whole messages,
# so the wait buys nothing: over https it held every request back a round
# trip, behind the end of the TLS handshake, and it held back each small
# chunk of a streamed reply. bend-kit-wire does not set the option.
#
# Trusted, not proved: `socket.nodelay` sets TCP_NODELAY on the socket it is
# given and gives the same socket back, open, whether or not the system took
# the option. It changes when octets leave, never which. It is foreign C and
# JS (`nodelay.c`, `nodelay.js`), one setsockopt call each, which no law
# reaches.
import Base

# a connected socket that sends at once from here on
def socket.nodelay(sock: Socket) -> IO(Socket):
  import "./nodelay.c"
  import "./nodelay.js"
