# ezhttp/src/log: a log line written to stdout or stderr that a server
# outlives. The runtime's own writes (`IO.print`, `IO.print_err`) end the
# program when a write fails, as on a full disk or a pipe whose reader has
# gone, and wait for as long as a reader does not read, with every request
# waiting too. These drop such a line, and the server goes on.
#
# A line is written whole or not at all, and two lines are never mixed. One
# of more than PIPE_BUF octets (4096 on Linux, 512 on macOS) is cut short.
# The next line that gets through has one before it saying how many were
# dropped, as `log: 3 lines dropped`.
#
# Trusted, not proved: `log.line` writes the text and a newline to stderr
# when `fd` is 2 and to stdout otherwise, or nothing, without ending the
# program. It is foreign C and JS (`log.c`, `log.js`) which no law reaches.
# It asks the system first whether the stream takes octets now, so it does
# not wait on a pipe, a socket or a file. A terminal that has nearly stopped
# reading can still make it wait, as can another process that fills the pipe
# between the question and the write, and the JS twin without Bun's FFI
# writes without asking. It leaves the stream's flags alone, as other
# processes share them. `IO.print` on the same stream keeps a buffer of its
# own, so a program that uses both can see lines out of order or one inside
# another.
import Base

# write a line to stderr (fd 2) or stdout (any other fd), or drop it
def log.line(fd: U32, line: String) -> IO(Unit):
  import "./log.c"
  import "./log.js"

# a line on stdout, or nothing
def log.out(line: String) -> IO(Unit):
  log.line(1, line)

# a line on stderr, or nothing
def log.err(line: String) -> IO(Unit):
  log.line(2, line)
