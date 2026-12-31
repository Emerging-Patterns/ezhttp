// The twin of idle.c: one setting, shared by every copy of this package.
io_eff(CID(idle.within), (ms) => {
  globalThis.ezhttpIdle1 = ms;
  return { $: "Unit" };
});
io_eff(CID(idle.most), (ms) => globalThis.ezhttpIdle1 ?? ms);
