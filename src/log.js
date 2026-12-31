// The twin of log.c. It asks with select, through Bun's FFI, and writes as if
// the answer were yes where there is none. The function has no name and keeps
// its state to itself, so in a program that holds two versions of this package
// neither copy takes the other's.
io_eff(CID(log.line), (() => {
  const fs = require("fs");
  const max = process.platform === "darwin" ? 512 : 4096;
  const streams = [1, 2].map((fd) => ({ fd, rest: null, dropped: 0 }));
  const ready = (fd) => {
    try {
      const sys = io_sys();
      const set = new Uint8Array(128);
      set[fd >> 3] = 1 << (fd & 7);
      const now = new BigInt64Array(2);
      return sys.select(fd + 1, null, sys.ptr(set), null, sys.ptr(now)) > 0;
    } catch (_) {
      return true;
    }
  };
  const put = (fd, data) => {
    if (!ready(fd)) {
      return 0;
    }
    try {
      return fs.writeSync(fd, data);
    } catch (_) {
      return 0;
    }
  };
  const flush = (s) => {
    if (s.rest !== null) {
      const n = put(s.fd, s.rest);
      s.rest = n < s.rest.length ? s.rest.subarray(n) : null;
    }
    return s.rest === null;
  };
  const same = () => {
    try {
      const a = fs.fstatSync(1);
      const b = fs.fstatSync(2);
      return a.dev === b.dev && a.ino === b.ino;
    } catch (_) {
      return false;
    }
  };
  return (fd, text) => {
    const k = fd === 2 ? 1 : 0;
    const s = streams[k];
    const other = streams[1 - k];
    if (!flush(s) || (other.rest !== null && same() && !flush(other))) {
      s.dropped += 1;
      return { $: "Unit" };
    }
    const note = s.dropped > 0
      ? io_bytes("log: " + s.dropped + " lines dropped\n") : io_bytes("");
    const line = io_bytes(text);
    let take = Math.min(line.length, max - note.length - 1);
    while (take > 0 && take < line.length && (line[take] & 0xc0) === 0x80) {
      take -= 1;
    }
    const out = Buffer.concat([note, line.subarray(0, take), io_bytes("\n")]);
    const n = put(s.fd, out);
    if (n <= 0) {
      s.dropped += 1;
    } else {
      s.dropped = 0;
      s.rest = n < out.length ? out.subarray(n) : null;
    }
    return { $: "Unit" };
  };
})());
