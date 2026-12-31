# Stopping a server on SIGTERM or SIGINT: trusted effects (stop.c, stop.js).
# What is decided with them is in step.bend. Only Linux stops cleanly; on
# other systems and in JS builds a signal ends the process at once.
import Base

# the limit a serve stops within, in ms, when it is starting: the program's
# (stop.limit), else `ms`; 0 when it does not stop on a signal. A signal that
# is ignored or handled already is left alone.
def stop.watch(ms: U32) -> IO(U32):
  import "./stop.c"
  import "./stop.js"

# name the limit of the serves that start from now on (0: do not stop)
def stop.limit(ms: U32) -> IO(Unit):
  import "./stop.c"
  import "./stop.js"

# the next connection, or ECANCELED once a stop is asked and none is queued;
# the listener is ended with that answer (ez_stop_end_listener in stop.c)
def stop.accept(
  listener: Listener
) -> IO(Listener & Result<&1, &1, U32 & String, Socket>):
  import "./stop.c"
  import "./stop.js"

# whether a stop is asked
def stop.asked() -> IO(Bool):
  import "./stop.c"
  import "./stop.js"

# bend-kit-wire's recv.words, for a connection that waits for a request
def stop.recv(
  sock: Socket,
  max: U32,
  ms: U32
) -> IO(Socket & Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./stop.c"
  import "./stop.js"

# one connection of a serve that never ends has ended
def stop.leave() -> IO(Unit):
  import "./stop.c"
  import "./stop.js"

# wait for a signal, then until `ms` have passed since it or nothing is open:
# the ms since the signal, and how much is still open
def stop.wait(ms: U32) -> IO(U32 & U32):
  import "./stop.c"
  import "./stop.js"

# end the connections that wait for a request, or with `all` every one open
def stop.cut(all: Bool) -> IO(Unit):
  import "./stop.c"
  import "./stop.js"
