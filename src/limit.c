// limit.narrow: the C build takes a head of any size the laws allow, so the
// number given comes back.

// A program that holds two versions of this package has both copies of this
// file in its one C file. The effect's name holds the package's hash, so the
// names made from it are this copy's own.
#define LIMIT_OWN(eff, part) eff##_##part
#define limit_run LIMIT_OWN(CID(limit.narrow), run)
#define limit_use LIMIT_OWN(CID(limit.narrow), use)

Term limit_run(Env e, Term* f, IoWork* w) {
  return f[0];
}

static void __attribute__((constructor)) limit_use(void) {
  io_eff(CID(limit.narrow), limit_run);
}

#undef limit_use
#undef limit_run
#undef LIMIT_OWN
