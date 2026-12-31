// log.line: a line written to stdout or stderr without waiting and without
// ending the program; a line that cannot be written is dropped and counted.
#include <errno.h>
#include <limits.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

// A program that holds two versions of this package has both copies of this
// file in its one C file. The effect's name holds the package's hash, so
// names made from it are this copy's own.
#define LOG_OWN(eff, part) eff##_##part
#define log_stream LOG_OWN(CID(log.line), stream)
#define log_streams LOG_OWN(CID(log.line), streams)
#define log_try LOG_OWN(CID(log.line), try)
#define log_flush LOG_OWN(CID(log.line), flush)
#define log_same LOG_OWN(CID(log.line), same)
#define log_put LOG_OWN(CID(log.line), put)
#define log_run LOG_OWN(CID(log.line), run)
#define log_use LOG_OWN(CID(log.line), use)

// for stdout and stderr: what is left of a line written in part, and how many
// lines were dropped since the last one written
typedef struct {
  char rest[PIPE_BUF];
  size_t len;
  unsigned long long dropped;
} log_stream;

static log_stream log_streams[2];

// how many octets were written, 0 or less when none could be without waiting.
// A writable pipe takes PIPE_BUF octets at once, and whole. SIGPIPE is
// ignored by the runtime, so a reader that has gone is an error like others.
static ssize_t log_try(int fd, const char* p, size_t n) {
  struct pollfd at = { fd, POLLOUT, 0 };
  if (poll(&at, 1, 0) != 1 || !(at.revents & POLLOUT)) {
    return -1;
  }
  return write(fd, p, n);
}

// write what is left of a line: 1 when nothing is
static int log_flush(int k) {
  log_stream* s = &log_streams[k];
  if (s->len > 0) {
    ssize_t w = log_try(k + 1, s->rest, s->len);
    if (w > 0) {
      s->len -= (size_t)w;
      memmove(s->rest, s->rest + w, s->len);
    }
  }
  return s->len == 0;
}

// whether stdout and stderr are one file, as after 2>&1
static int log_same(void) {
  struct stat a;
  struct stat b;
  return fstat(1, &a) == 0 && fstat(2, &b) == 0
    && a.st_dev == b.st_dev && a.st_ino == b.st_ino;
}

static void log_put(int k, const char* text, size_t n) {
  log_stream* s = &log_streams[k];
  // a half line goes before anything else reaches its file
  if (!log_flush(k)
    || (log_streams[!k].len > 0 && log_same() && !log_flush(!k))) {
    s->dropped += 1;
    return;
  }
  char out[PIPE_BUF];
  size_t m = 0;
  if (s->dropped > 0) {
    m = (size_t)snprintf(out, sizeof out, "log: %llu lines dropped\n",
      s->dropped);
  }
  size_t take = n;
  if (take > sizeof out - m - 1) {
    // cut between two characters
    take = sizeof out - m - 1;
    while (take > 0 && (text[take] & 0xC0) == 0x80) {
      take -= 1;
    }
  }
  memcpy(out + m, text, take);
  m += take;
  out[m++] = '\n';
  ssize_t w = log_try(k + 1, out, m);
  if (w <= 0) {
    s->dropped += 1;
    return;
  }
  s->dropped = 0;
  s->len = m - (size_t)w;
  memcpy(s->rest, out + w, s->len);
}

Term log_run(Env e, Term* f, IoWork* w) {
  uint64_t n = 0;
  int k = (u32)f[0] == 2;
  char* text = io_cstr(e, f[1], &n);
  log_put(k, text, n);
  free(text);
  return term_pak(CID_Unit, 0);
}

static void __attribute__((constructor)) log_use(void) {
  io_eff(CID(log.line), log_run);
}

#undef log_use
#undef log_run
#undef log_put
#undef log_same
#undef log_flush
#undef log_try
#undef log_streams
#undef log_stream
#undef LOG_OWN
