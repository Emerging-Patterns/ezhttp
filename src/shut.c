// socket.waits: whether octets wait, looked at and left there. socket.shut:
// the sending side of a connected socket ended, the socket given
// back. A system that refuses leaves it as it was, and closing it ends both.
#include <sys/socket.h>

// Names made with the effect's, which holds the package hash, so that two
// versions of this package in one program do not clash.
#define SHUT_OWN(eff, part) eff##_##part
#define shut_run SHUT_OWN(CID(socket.shut), run)
#define shut_use SHUT_OWN(CID(socket.shut), use)

Term shut_run(Env e, Term* f, IoWork* w) {
  intptr_t hand = (intptr_t)io_hand_v(f[0]);
  shutdown((int)hand, SHUT_WR);
  return io_hand(hand);
}

static void __attribute__((constructor)) shut_use(void) {
  io_eff(CID(socket.shut), shut_run);
}

#define waits_run SHUT_OWN(CID(socket.waits), run)
#define waits_use SHUT_OWN(CID(socket.waits), use)

Term waits_run(Env e, Term* f, IoWork* w) {
  intptr_t hand = (intptr_t)io_hand_v(f[0]);
  char c;
  int waits = recv((int)hand, &c, 1, MSG_PEEK | MSG_DONTWAIT) > 0;
  return io_tup(e, io_hand(hand), term_pak(waits ? CID(True) : CID(False), 0));
}

static void __attribute__((constructor)) waits_use(void) {
  io_eff(CID(socket.waits), waits_run);
}

#undef waits_use
#undef waits_run

#undef shut_use
#undef shut_run
#undef SHUT_OWN
