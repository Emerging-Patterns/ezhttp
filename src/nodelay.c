// socket.nodelay: TCP_NODELAY set on a connected socket, which is given back.
// A system that refuses the option leaves the socket as it was, and sends on
// it still arrive, only later.
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/socket.h>

Term ezhttp_nodelay_run(Env e, Term* f, IoWork* w) {
  intptr_t hand = (intptr_t)io_hand_v(f[0]);
  int one = 1;
  setsockopt((int)hand, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
  return io_hand(hand);
}

static void __attribute__((constructor)) ezhttp_nodelay_use(void) {
  io_eff(CID(socket.nodelay), ezhttp_nodelay_run);
}
