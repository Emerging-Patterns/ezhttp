// socket.nodelay: TCP_NODELAY set on a connected socket, which is given back.
// A system that refuses the option leaves the socket as it was, and sends on
// it still arrive, only later.
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/socket.h>

// A program that holds two versions of this package has both copies of this
// file in its one C file. The effect's name holds the package's hash, so
// names made from it are this copy's own.
#define NODELAY_OWN(eff, part) eff##_##part
#define nodelay_run NODELAY_OWN(CID(socket.nodelay), run)
#define nodelay_use NODELAY_OWN(CID(socket.nodelay), use)

Term nodelay_run(Env e, Term* f, IoWork* w) {
  intptr_t hand = (intptr_t)io_hand_v(f[0]);
  int one = 1;
  setsockopt((int)hand, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
  return io_hand(hand);
}

static void __attribute__((constructor)) nodelay_use(void) {
  io_eff(CID(socket.nodelay), nodelay_run);
}

#undef nodelay_use
#undef nodelay_run
#undef NODELAY_OWN
