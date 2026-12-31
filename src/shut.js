// The twin of shut.c. SHUT_WR is 1 on Linux and macOS. The runtime's table of
// system calls has no shutdown, so it is loaded here, on its first use.
let ezhttpShutdown;
io_eff(CID(socket.shut), (socket) => {
  if (ezhttpShutdown === undefined) {
    const ffi = require("bun:ffi");
    const lib = process.platform === "darwin" ? "libSystem.dylib" : "libc.so.6";
    ezhttpShutdown = ffi.dlopen(lib, {
      shutdown: { args: ["i32", "i32"], returns: "i32" },
    }).symbols.shutdown;
  }
  ezhttpShutdown(socket, 1);
  return socket;
});
// MSG_PEEK is 2 on Linux and macOS, and the socket does not block.
io_eff(CID(socket.waits), (socket) => {
  const sys = io_sys();
  const c = new Uint8Array(1);
  return io_tup(socket, Number(sys.recv(socket, sys.ptr(c), 1, 2)) > 0);
});
