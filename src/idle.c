// The idle time a program named (src/idle.bend).

// What every copy of this package in a program shares: one setting.
#ifndef EZHTTP_IDLE_1
#define EZHTTP_IDLE_1
static struct { int set; u32 ms; } ez_idle;
#endif

// Each copy's own: names made with the effect's, which holds the package hash.
#define EZ_IDLE_OWN(eff, part) eff##_##part

#ifdef CID(idle.within)

#define idle_within_run EZ_IDLE_OWN(CID(idle.within), run)
#define idle_within_use EZ_IDLE_OWN(CID(idle.within), use)

Term idle_within_run(Env e, Term* f, IoWork* w) {
  ez_idle.set = 1;
  ez_idle.ms = (u32)f[0];
  return term_pak(CID_Unit, 0);
}

static void __attribute__((constructor)) idle_within_use(void) {
  io_eff(CID(idle.within), idle_within_run);
}

#undef idle_within_run
#undef idle_within_use

#endif

#ifdef CID(idle.most)

#define idle_most_run EZ_IDLE_OWN(CID(idle.most), run)
#define idle_most_use EZ_IDLE_OWN(CID(idle.most), use)

Term idle_most_run(Env e, Term* f, IoWork* w) {
  return (Term)(ez_idle.set ? ez_idle.ms : (u32)f[0]);
}

static void __attribute__((constructor)) idle_most_use(void) {
  io_eff(CID(idle.most), idle_most_run);
}

#undef idle_most_run
#undef idle_most_use

#endif

#undef EZ_IDLE_OWN
