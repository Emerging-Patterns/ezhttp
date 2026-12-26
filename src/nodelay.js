// The twin of nodelay.c. IPPROTO_TCP is 6 and TCP_NODELAY 1 on Linux and macOS.
function ezhttp_nodelay(socket) {
  const sys = io_sys();
  const one = new Int32Array([1]);
  sys.setsockopt(socket, 6, 1, sys.ptr(one), 4);
  return socket;
}

io_eff(CID(socket.nodelay), ezhttp_nodelay);
