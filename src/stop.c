// Stopping a server on SIGTERM or SIGINT (src/stop.bend); what is decided is
// in step.bend. Only Linux stops cleanly: elsewhere nothing is caught, a
// signal ends the process as it always did, and the accept and the receive
// below do what bend-kit-wire's do.

// bend-kit-wire's receive, whose C this leans on: recheck when that package
// changes. A program that uses an effect below uses it too, since a server
// reads the rest of a request with it.
Term wire_recv_words_run(Env e, Term* f, IoWork* w);

#include <errno.h>
#include <sys/socket.h>

#define EZ_STOP_OWN(eff, part) eff##_##part

#ifdef __linux__

// What this file takes from the runtime's C, by its shape: a Bend that changed
// one fails the build here. What no type says (that a parked receive is in
// `io_park` under the function it parked with, and parks again with its own)
// the flake check `stops` asks of a running server.
#define EZ_STOP_IS(x, type) _Static_assert(_Generic((x), type: 1, default: 0), \
  "stop.c needs the runtime of bend 2.0.41: " #x)
EZ_STOP_IS(&io_eff, void (*)(u32, Term (*)(Env, Term*, IoWork*)));
EZ_STOP_IS(&io_wait_on, Term (*)(IoWork*, int, short, u64, IoPack));
EZ_STOP_IS(&io_tick, u64 (*)(void));
EZ_STOP_IS((IoPack)0, Term (*)(Env, IoWork*));
EZ_STOP_IS(((IoWork*)0)->hand, intptr_t);
EZ_STOP_IS(((IoWork*)0)->size, u64);
EZ_STOP_IS(((IoWork*)0)->pack, IoPack);
EZ_STOP_IS(((IoWork*)0)->next, IoWork*);
EZ_STOP_IS(io_park, IoWork*);
#undef EZ_STOP_IS

// What every copy of this package in a program shares: one signal is one stop.
#ifndef EZHTTP_STOP_1
#define EZHTTP_STOP_1

#include <poll.h>
#include <signal.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <sys/stat.h>

static struct {
  volatile sig_atomic_t asked;
  int   sig[2];    // a byte once a signal has come, and it is never read
  int   over[2];   // a byte when a connection or an accept loop ends
  int   caught;    // a handler of ours is in place
  int   set;       // the program named a limit
  u32   limit;     // that limit, in ms (0: do not stop)
  u32   armed;     // the limit in force (0: not watching)
  u32   loops;     // accept loops still accepting
  u32   taken;     // connections accepted since the signal
  int   graced;    // idle connections are being ended
  u64   since;     // when the loop first saw the signal
  ino_t* conns;    // by descriptor, the socket a stopping serve accepted there
  u32   room;
  struct ez_stop_set { ino_t ino; int fd; }* sets; // by listener, its epoll
  u32   sets_room;
} ez_stop = { .sig = { -1, -1 }, .over = { -1, -1 } };

// Only async-signal-safe calls. A second signal ends the process at once.
static void ez_stop_on(int sig) {
  if (ez_stop.asked) _exit(128 + sig);
  ez_stop.asked = sig;
  int was = errno;
  if (write(ez_stop.sig[1], "s", 1)) {}
  errno = was;
}

// The hard timer: its own thread, so a handler stuck in a loop cannot hold it
// back. It ends the process 1 s after the limit.
static void* ez_stop_timer(void* arg) {
  struct pollfd p = { ez_stop.sig[0], POLLIN, 0 };
  while (poll(&p, 1, -1) < 0 && errno == EINTR) {}
  u64 ms = (u64)ez_stop.armed + 1000;
  struct timespec t = { ms / 1000, ms % 1000 * 1000000 };
  while (nanosleep(&t, &t) && errno == EINTR) {}
  static const char line[] = "ezhttp: not stopped in time, ending\n";
  if (ftrylockfile(stdout) == 0) fflush(stdout);
  if (write(2, line, sizeof line - 1)) {}
  _exit(0);
}

static void ez_stop_wake(void) {
  if (ez_stop.asked && write(ez_stop.over[1], "w", 1)) {}
}

static int ez_stop_pipe(int* fds) {
  if (pipe(fds)) return -1;
  for (int i = 0; i < 2; i += 1) {
    fcntl(fds[i], F_SETFD, FD_CLOEXEC);
    fcntl(fds[i], F_SETFL, O_NONBLOCK);
  }
  return 0;
}

// Catch each signal that nobody ignores or handles; with one caught, start the
// timer.
static void ez_stop_catch(void) {
  if (ez_stop_pipe(ez_stop.sig) || ez_stop_pipe(ez_stop.over)) {
    err_fail("stop: no pipe");
  }
  int sigs[2] = { SIGTERM, SIGINT };
  struct sigaction was[2];
  for (int i = 0; i < 2; i += 1) {
    sigaction(sigs[i], NULL, &was[i]);
    ez_stop.caught |= was[i].sa_handler == SIG_DFL;
  }
  if (!ez_stop.caught) return;
  sigset_t all, old;
  sigfillset(&all);
  pthread_sigmask(SIG_SETMASK, &all, &old);
  pthread_t tid;
  if (pthread_create(&tid, NULL, ez_stop_timer, NULL)) {
    err_fail("stop: no timer");
  }
  pthread_detach(tid);
  pthread_sigmask(SIG_SETMASK, &old, NULL);
  struct sigaction sa = { .sa_handler = ez_stop_on, .sa_flags = SA_RESTART };
  for (int i = 0; i < 2; i += 1) {
    if (was[i].sa_handler == SIG_DFL) sigaction(sigs[i], &sa, NULL);
  }
}

static void ez_stop_note(int fd) {
  struct stat at;
  if ((u32)fd >= ez_stop.room) {
    u32 room = (u32)fd * 2 + 64;
    ez_stop.conns = io_mem(realloc(ez_stop.conns, room * sizeof(ino_t)));
    memset(ez_stop.conns + ez_stop.room, 0,
      (room - ez_stop.room) * sizeof(ino_t));
    ez_stop.room = room;
  }
  ez_stop.conns[fd] = fstat(fd, &at) ? 0 : at.st_ino;
}

// How many noted connections are still open, and shut them when asked. A
// descriptor that holds something else by now is one that has ended, and is
// left alone.
static u32 ez_stop_open(int shut) {
  struct stat at;
  u32 open = 0;
  for (u32 fd = 0; fd < ez_stop.room; fd += 1) {
    if (ez_stop.conns[fd] == 0) continue;
    if (fstat((int)fd, &at) || !S_ISSOCK(at.st_mode)
      || at.st_ino != ez_stop.conns[fd]) {
      ez_stop.conns[fd] = 0;
      continue;
    }
    if (shut) shutdown((int)fd, SHUT_RDWR);
    open += 1;
  }
  return open;
}

// The epoll descriptor that a listener's accepts wait on, for the listener and
// the signal; made once, and again if the descriptor holds another socket.
static int ez_stop_set(int fd) {
  struct stat at;
  if (fstat(fd, &at)) return -1;
  if ((u32)fd >= ez_stop.sets_room) {
    u32 room = (u32)fd * 2 + 64;
    size_t size = sizeof(struct ez_stop_set);
    ez_stop.sets = io_mem(realloc(ez_stop.sets, room * size));
    memset(ez_stop.sets + ez_stop.sets_room, 0,
      (room - ez_stop.sets_room) * size);
    ez_stop.sets_room = room;
  }
  struct ez_stop_set* s = &ez_stop.sets[fd];
  if (s->ino == at.st_ino) return s->fd;
  if (s->ino != 0) close(s->fd);
  s->ino = 0;
  int set = epoll_create1(EPOLL_CLOEXEC);
  struct epoll_event a = { .events = EPOLLIN };
  if (set < 0 || epoll_ctl(set, EPOLL_CTL_ADD, fd, &a)
    || epoll_ctl(set, EPOLL_CTL_ADD, ez_stop.sig[0], &a)) {
    int code = errno;
    if (set >= 0) close(set);
    errno = code;
    return -1;
  }
  *s = (struct ez_stop_set){ at.st_ino, set };
  return set;
}

static void ez_stop_unset(int fd) {
  if ((u32)fd < ez_stop.sets_room && ez_stop.sets[fd].ino != 0) {
    close(ez_stop.sets[fd].fd);
    ez_stop.sets[fd].ino = 0;
  }
}

// The one place where a stopping serve ends its listener: nothing more is
// accepted by the system, and what it had queued and no accept took is reset.
// This acts on the socket, not on this descriptor of it, so a serve whose
// listener another process also serves must skip it and only close its own
// descriptor.
static void ez_stop_end_listener(int fd) {
  shutdown(fd, SHUT_RD);
}

// the most connections taken after a signal, so that a listener that never
// runs dry does not hold the stop up
#ifndef EZ_STOP_TAKE_MOST
#define EZ_STOP_TAKE_MOST 4096
#endif

#endif

// Each copy's own: names made with the effect's, which holds the package hash.
#define stop_accept_more EZ_STOP_OWN(CID(stop.accept), more)
#define stop_accept_run EZ_STOP_OWN(CID(stop.accept), run)
#define stop_accept_use EZ_STOP_OWN(CID(stop.accept), use)
#define stop_recv_orig EZ_STOP_OWN(CID(stop.recv), orig)
#define stop_recv_more EZ_STOP_OWN(CID(stop.recv), more)
#define stop_recv_run EZ_STOP_OWN(CID(stop.recv), run)
#define stop_recv_use EZ_STOP_OWN(CID(stop.recv), use)
#define stop_watch_run EZ_STOP_OWN(CID(stop.watch), run)
#define stop_watch_use EZ_STOP_OWN(CID(stop.watch), use)
#define stop_limit_run EZ_STOP_OWN(CID(stop.limit), run)
#define stop_limit_use EZ_STOP_OWN(CID(stop.limit), use)
#define stop_asked_run EZ_STOP_OWN(CID(stop.asked), run)
#define stop_asked_use EZ_STOP_OWN(CID(stop.asked), use)
#define stop_leave_run EZ_STOP_OWN(CID(stop.leave), run)
#define stop_leave_use EZ_STOP_OWN(CID(stop.leave), use)
#define stop_wait_more EZ_STOP_OWN(CID(stop.wait), more)
#define stop_wait_run EZ_STOP_OWN(CID(stop.wait), run)
#define stop_wait_use EZ_STOP_OWN(CID(stop.wait), use)
#define stop_cut_run EZ_STOP_OWN(CID(stop.cut), run)
#define stop_cut_use EZ_STOP_OWN(CID(stop.cut), use)

#ifdef CID(stop.recv)

static IoPack stop_recv_orig;

// bend-kit-wire's receive, under a name of its own: a parked receive with this
// one is a connection that waits for a request.
static Term stop_recv_more(Env e, IoWork* w) {
  Term x = stop_recv_orig(e, w);
  if (x == IO_PARK) w->pack = stop_recv_more;
  return x;
}

Term stop_recv_run(Env e, Term* f, IoWork* w) {
  Term x = wire_recv_words_run(e, f, w);
  if (x == IO_PARK) {
    stop_recv_orig = w->pack;
    w->pack = stop_recv_more;
    if (ez_stop.graced) shutdown((int)w->hand, SHUT_RD);
  }
  return x;
}

static void __attribute__((constructor)) stop_recv_use(void) {
  io_eff(CID(stop.recv), stop_recv_run);
}

#endif

#ifdef CID(stop.accept)

// The accept of a serve that stops: it waits on the listener's set.
static Term stop_accept_more(Env e, IoWork* w) {
  int fd = (int)w->hand;
  if (ez_stop.asked) w->size = 1;
  for (;;) {
    int full = ez_stop.taken >= EZ_STOP_TAKE_MOST;
    int got = full ? -1 : accept(fd, NULL, NULL);
    if (got >= 0) {
      if (fcntl(got, F_SETFL, fcntl(got, F_GETFL) | O_NONBLOCK) < 0) {
        close(got);
        continue;
      }
      ez_stop.taken += w->size;
      ez_stop_note(got);
      return io_tup(e, io_hand(fd), io_done(e, io_hand(got)));
    }
    int code = full ? EAGAIN : errno;
    if (code == EINTR) continue;
    if (code == EAGAIN || code == EWOULDBLOCK) {
      if (w->size) {
        // Here and now: the program closes the listener only some way further
        // on (about 1 ms on a busy machine), and whoever connects in between
        // is accepted by the system and then reset.
        ez_stop_end_listener(fd);
        code = ECANCELED;
        ez_stop.loops -= 1;
        ez_stop_unset(fd);
        ez_stop_wake();
      } else {
        int set = ez_stop_set(fd);
        if (set >= 0) {
          return io_wait_on(w, set, POLLIN, 0, stop_accept_more);
        }
        code = errno;
      }
    }
    return io_tup(e, io_hand(fd), io_fail(e, code, NULL));
  }
}

Term stop_accept_run(Env e, Term* f, IoWork* w) {
  w->hand = (intptr_t)io_hand_v(f[0]);
  w->size = 0;
  return stop_accept_more(e, w);
}

static void __attribute__((constructor)) stop_accept_use(void) {
  io_eff(CID(stop.accept), stop_accept_run);
}

#endif

#ifdef CID(stop.watch)

// The limit in force for a serve that is starting: the program's, else the
// one given; 0 when it does not stop on a signal.
Term stop_watch_run(Env e, Term* f, IoWork* w) {
  u32 limit = ez_stop.set ? ez_stop.limit : (u32)f[0];
  if (limit != 0 && ez_stop.sig[0] < 0) ez_stop_catch();
  if (!ez_stop.caught) limit = 0;
  if (limit != 0) {
    ez_stop.armed = limit;
    ez_stop.loops += 1;
  }
  return (Term)limit;
}

static void __attribute__((constructor)) stop_watch_use(void) {
  io_eff(CID(stop.watch), stop_watch_run);
}

#endif

#ifdef CID(stop.limit)

Term stop_limit_run(Env e, Term* f, IoWork* w) {
  ez_stop.set = 1;
  ez_stop.limit = (u32)f[0];
  return term_pak(CID_Unit, 0);
}

static void __attribute__((constructor)) stop_limit_use(void) {
  io_eff(CID(stop.limit), stop_limit_run);
}

#endif

#ifdef CID(stop.asked)

Term stop_asked_run(Env e, Term* f, IoWork* w) {
  return term_pak(ez_stop.asked ? CID(True) : CID(False), 0);
}

static void __attribute__((constructor)) stop_asked_use(void) {
  io_eff(CID(stop.asked), stop_asked_run);
}

#endif

#ifdef CID(stop.leave)

Term stop_leave_run(Env e, Term* f, IoWork* w) {
  ez_stop_wake();
  return term_pak(CID_Unit, 0);
}

static void __attribute__((constructor)) stop_leave_use(void) {
  io_eff(CID(stop.leave), stop_leave_run);
}

#endif

#ifdef CID(stop.wait)

// Waits for the signal, then until `w->size` ms have passed since it or nothing
// is open: the ms since the signal, and what is still open.
static Term stop_wait_more(Env e, IoWork* w) {
  if (!ez_stop.asked) {
    return io_wait_on(w, ez_stop.sig[0], POLLIN, 0, stop_wait_more);
  }
  if (!ez_stop.since) ez_stop.since = io_tick();
  char c[64];
  while (read(ez_stop.over[0], c, sizeof c) > 0) {}
  u64 ms = (io_tick() - ez_stop.since) / 1000000;
  u32 open = ez_stop.loops + ez_stop_open(0);
  if (open != 0 && ms < w->size) {
    return io_wait_on(w, ez_stop.over[0], POLLIN,
      ez_stop.since + w->size * 1000000, stop_wait_more);
  }
  return io_tup(e, (Term)(u32)ms, (Term)open);
}

Term stop_wait_run(Env e, Term* f, IoWork* w) {
  w->size = (u32)f[0];
  return stop_wait_more(e, w);
}

static void __attribute__((constructor)) stop_wait_use(void) {
  io_eff(CID(stop.wait), stop_wait_run);
}

#endif

#ifdef CID(stop.cut)

// End the connections that wait for a request, or every one still open.
Term stop_cut_run(Env e, Term* f, IoWork* w) {
  if (term_aux(f[0]) == CID(True)) {
    ez_stop_open(1);
  } else {
    ez_stop.graced = 1;
#ifdef CID(stop.recv)
    io_parked(a) {
      if (a->pack == stop_recv_more) shutdown((int)a->hand, SHUT_RD);
    }
#endif
  }
  return term_pak(CID_Unit, 0);
}

static void __attribute__((constructor)) stop_cut_use(void) {
  io_eff(CID(stop.cut), stop_cut_run);
}

#endif

#undef stop_accept_more
#undef stop_accept_run
#undef stop_accept_use
#undef stop_recv_orig
#undef stop_recv_more
#undef stop_recv_run
#undef stop_recv_use
#undef stop_watch_run
#undef stop_watch_use
#undef stop_limit_run
#undef stop_limit_use
#undef stop_asked_run
#undef stop_asked_use
#undef stop_leave_run
#undef stop_leave_use
#undef stop_wait_more
#undef stop_wait_run
#undef stop_wait_use
#undef stop_cut_run
#undef stop_cut_use
#undef EZ_STOP_OWN

#else

#define STOP_RUN(eff) Term eff##_run(Env e, Term* f, IoWork* w)
#define STOP_USE(eff, run) \
  static void __attribute__((constructor)) eff##_use(void) { io_eff(eff, run); }
// the same for this file's own run of `eff`
#define STOP_OURS(eff) \
  static void __attribute__((constructor)) eff##_use(void) { \
    io_eff(eff, eff##_run); \
  }

#ifdef CID(stop.recv)
STOP_USE(CID(stop.recv), wire_recv_words_run)
#endif

// A serve asks for this one only when `watch` gave it a limit.
#ifdef CID(stop.accept)
STOP_RUN(CID(stop.accept)) {
  intptr_t fd = (intptr_t)io_hand_v(f[0]);
  return io_tup(e, io_hand(fd), io_fail(e, ENOSYS, NULL));
}
STOP_OURS(CID(stop.accept))
#endif

#ifdef CID(stop.watch)
STOP_RUN(CID(stop.watch)) {
  return 0;
}
STOP_OURS(CID(stop.watch))
#endif

#ifdef CID(stop.limit)
STOP_RUN(CID(stop.limit)) {
  return term_pak(CID_Unit, 0);
}
STOP_OURS(CID(stop.limit))
#endif

#ifdef CID(stop.asked)
STOP_RUN(CID(stop.asked)) {
  return term_pak(CID(False), 0);
}
STOP_OURS(CID(stop.asked))
#endif

#ifdef CID(stop.leave)
STOP_RUN(CID(stop.leave)) {
  return term_pak(CID_Unit, 0);
}
STOP_OURS(CID(stop.leave))
#endif

#ifdef CID(stop.wait)
STOP_RUN(CID(stop.wait)) {
  return io_tup(e, 0, 0);
}
STOP_OURS(CID(stop.wait))
#endif

#ifdef CID(stop.cut)
STOP_RUN(CID(stop.cut)) {
  return term_pak(CID_Unit, 0);
}
STOP_OURS(CID(stop.cut))
#endif

#undef STOP_RUN
#undef STOP_USE
#undef STOP_OURS

#endif
