# proofs of laws/KeptConnectionIsOneServers.bend
import Base
import ../src/keep.bend as Keep
import ../laws/KeptConnectionIsOneServers.bend as Laws
import ./lemmas/BaseEqualities.bend as M
import ./lemmas/CookieStrings.bend as Strings
import ./lemmas/EqualMeansOne.bend as One

def Laws.same_is_one(a, b, e):
  match a b:
    case Keep.Origin{+sa, +ha, +pa} Keep.Origin{+sb, +hb, +pb}:
      +S = Cmp.is_eq(Bool.cmp(sa, sb))
      +P = U32.is_eq(pa, pb)
      +H = String.eq(ha, hb)
      +ph = M.eq.and.right(S, Bool.and(P, H), e)
      Equal.trans(Keep.Origin, Keep.Origin{sa, ha, pa}, Keep.Origin{sb, ha, pa},
        Keep.Origin{sb, hb, pb},
        Equal.cong(Bool, Keep.Origin, s => Keep.Origin{s, ha, pa}, sa, sb,
          One.bool_eq(sa, sb, One.cmp_is_eq(Bool.cmp(sa, sb),
            M.eq.and.left(S, Bool.and(P, H), e)))),
        Equal.trans(Keep.Origin, Keep.Origin{sb, ha, pa}, Keep.Origin{sb, hb, pa},
          Keep.Origin{sb, hb, pb},
          Equal.cong(String, Keep.Origin, h => Keep.Origin{sb, h, pa}, ha, hb,
            One.string_eq_true(ha, hb, M.eq.and.right(P, H, ph))),
          Equal.cong(U32, Keep.Origin, p => Keep.Origin{sb, hb, p}, pa, pb,
            One.code_eq_true(pa, pb, M.eq.and.left(P, H, ph)))))

# LAW: three tests that hold hold together
law all_three:
  for +a: Bool
  for +b: Bool
  for +c: Bool
  for ea: {True{} == a : Bool}
  for eb: {True{} == b : Bool}
  for ec: {True{} == c : Bool}
  {Bool.and(a, Bool.and(b, c)) == True{} : Bool}

def all_three(a, b, c, ea, eb, ec):
  %ea : {Bool.and(_, Bool.and(b, c)) == True{} : Bool}
  %eb : {Bool.and(True{}, Bool.and(_, c)) == True{} : Bool}
  %ec : {Bool.and(True{}, Bool.and(True{}, _)) == True{} : Bool}
  {==}

def Laws.one_is_same(a):
  match a:
    case Keep.Origin{+s, +h, +p}:
      all_three(Cmp.is_eq(Bool.cmp(s, s)), U32.is_eq(p, p), String.eq(h, h),
        Equal.sym(Bool, Cmp.is_eq(Bool.cmp(s, s)), True{},
          Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Bool.cmp(s, s), EQ{},
            M.eq.bool_cmp_self(s))),
        Equal.sym(Bool, U32.is_eq(p, p), True{},
          Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(p, p), EQ{},
            M.eq.u32_cmp_self(p))),
        Equal.sym(Bool, String.eq(h, h), True{}, Strings.eq_self(h)))
