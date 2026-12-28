# proofs of laws/ReplyFieldsKeepTheirLine.bend
import Base
import ../src/safe.bend as Safe
import ../laws/ReplyFieldsKeepTheirLine.bend as Laws
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/SafeText.bend as M2

def Laws.value_refuses_break(a, cp, b, e):
  match a:
    case SNil{}:
      %Equal.sym(Bool, Safe.breaks(cp), True{}, e)
        : {Safe.all.step(Bool.not(_), _u => Safe.value(b)) == False{} : Bool}
      {==}
    case SCon{Chr{+x}, +t}:
      M2.step_false(Bool.not(Safe.breaks(x)), Safe.value(t ++ SCon{Chr{cp}, b}),
        Laws.value_refuses_break(t, cp, b, e))

def Laws.value_passes_other(cp, t, e):
  %Equal.sym(Bool, Safe.breaks(cp), False{}, e)
    : {Safe.all.step(Bool.not(_), _u => Safe.value(t)) == Safe.value(t) : Bool}
  {==}

# what is written for a character is not a CR, LF or NUL
def flat_char(
  b: Bool,
  +x: U32,
  e: {Safe.breaks(x) == b : Bool}
) -> {Safe.breaks(Bool.pick(U32, b, 32, x)) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

def Laws.flat_has_no_break(s):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      %Equal.sym(Bool,
        Safe.breaks(Bool.pick(U32, Safe.breaks(x), 32, x)), False{},
        flat_char(Safe.breaks(x), x, {==}))
        : {Safe.all.step(Bool.not(_), _u => Safe.value(Safe.flat(t)))
          == True{} : Bool}
      Laws.flat_has_no_break(t)

def Laws.flat_writes_space(a, cp, b, e):
  match a:
    case SNil{}:
      %Equal.sym(Bool, Safe.breaks(cp), True{}, e)
        : {SCon{Chr{Bool.pick(U32, _, 32, cp)}, Safe.flat(b)}
          == " " ++ Safe.flat(b) : String}
      {==}
    case SCon{Chr{+x}, +t}:
      Equal.cong(String, String,
        r => SCon{Chr{Bool.pick(U32, Safe.breaks(x), 32, x)}, r},
        Safe.flat(t ++ SCon{Chr{cp}, b}),
        Safe.flat(t) ++ " " ++ Safe.flat(b),
        Laws.flat_writes_space(t, cp, b, e))

def Laws.flat_keeps_value(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      %Equal.sym(Bool, Safe.breaks(x), False{},
        M1.eq.not.true(Safe.breaks(x),
          M2.step_left(Bool.not(Safe.breaks(x)), Safe.value(t), e)))
        : {SCon{Chr{Bool.pick(U32, _, 32, x)}, Safe.flat(t)}
          == SCon{Chr{x}, t} : String}
      Equal.cong(String, String, r => SCon{Chr{x}, r}, Safe.flat(t), t,
        Laws.flat_keeps_value(t,
          M2.step_right(Bool.not(Safe.breaks(x)), Safe.value(t), e)))

def Laws.reply_field_line(_name, _value, _t):
  {==}
