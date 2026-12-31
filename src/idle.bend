# How long a server keeps an idle connection: what the program named, held in
# C and JS because Bend has no value a later call can read. What is done with
# it is in step.bend. Trusted, not proved: foreign effects (idle.c, idle.js).
import Base

# name the idle time, in ms, of the serves that start from now on
def idle.within(ms: U32) -> IO(Unit):
  import "./idle.c"
  import "./idle.js"

# the idle time of a serve that is starting: the program's, else `ms`
def idle.most(ms: U32) -> IO(U32):
  import "./idle.c"
  import "./idle.js"
