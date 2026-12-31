# proofs of laws/UnquotePlusReadsSpaces.bend
import Base
import ../src/qs.bend as Qs
import ../laws/UnquotePlusReadsSpaces.bend as Laws
import ./UnquoteReadsEscapes.bend as P

def Laws.qs_unquote_plus(s):
  Equal.sym(String,
    Qs.utf.dec(Qs.toks(s, True{}, Qs.Plain{}), Qs.Idle{}),
    Qs.unquote.go(s, True{}, Qs.Walk{Qs.Plain{}, Qs.Read{Qs.Idle{}, ""}}),
    P.loop(s, True{}, Qs.Walk{Qs.Plain{}, Qs.Read{Qs.Idle{}, ""}}))

def Laws.qs_byte_plus(c, e):
  %e : {Bool.pick(U32, Bool.and(True{}, _), 32, Char.to_u32(c)) == 32 : U32}
  {==}
