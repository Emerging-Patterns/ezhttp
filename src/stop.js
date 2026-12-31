// The twin of stop.c. No JS build stops on a signal: `watch` gives no serve a
// limit, so no accept or wait here is asked for, and the receive of a waiting
// connection is bend-kit-wire's: the one it registered, found by its name in
// the runtime's table of effects. Recheck when Bend or that package changes.
io_eff(CID(stop.accept), (listener) => io_tup(listener, io_fail(38)));
// The table is there when this file loads, but bend-kit-wire's effects are not
// in it yet, so the receive is found on its first use.
if (typeof $0eff !== "object") {
  throw new Error("ezhttp: stop.js: no table of effects ($0eff): " +
    "this Bend is not one ezhttp knows");
}
let found;
io_eff(CID(stop.recv), (socket, max, ms, k) => {
  if (found === undefined) {
    const name = Object.keys($0eff).find((n) => n.endsWith("/wire:recv.words"));
    if (name === undefined) {
      throw new Error("ezhttp: stop.js: no \"wire:recv.words\" effect is " +
        "registered: this Bend or bend-kit-wire is not one ezhttp knows");
    }
    found = $0eff[name];
  }
  return found(socket, max, ms, k);
});
io_eff(CID(stop.watch), () => 0);
io_eff(CID(stop.limit), () => ({ $: "Unit" }));
io_eff(CID(stop.asked), () => false);
io_eff(CID(stop.leave), () => ({ $: "Unit" }));
io_eff(CID(stop.wait), () => io_tup(0, 0));
io_eff(CID(stop.cut), () => ({ $: "Unit" }));
