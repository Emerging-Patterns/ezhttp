# proofs of laws/ChunkSizeIgnoresExtension.bend
import Base
import ../src/http.bend as Http
import ../laws/ChunkSizeIgnoresExtension.bend as Laws
import ../laws/SplitAtCharacter.bend as L1
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/LoopsAreWalks.bend as L

# a size line's length, of the first piece of its split
law of_split:
  for +s: String
  {Http.hexlen(s)
    == Http.hex.go(String.trim(Http.first(String.split(s, ';'))), 0n) : Nat}

def of_split(s):
  Equal.cong(String, Nat, x => Http.hex.go(String.trim(x), 0n),
    Http.upto.loop(s, ';', ""), Http.first(String.split(s, ';')),
    L.upto(s, ';'))

def Laws.hexlen_ignores_extension(s, ext0, e):
  +ext = {ext0 : String}
  +x = {String.append(s, SCon{';', ext}) : String}
  Equal.trans(Nat,
    Http.hexlen(x),
    Http.hex.go(String.trim(s), 0n),
    Http.hexlen(s),
    Equal.trans(Nat,
      Http.hexlen(x),
      Http.hex.go(String.trim(Http.first(String.split(x, ';'))), 0n),
      Http.hex.go(String.trim(s), 0n),
      of_split(x),
      Equal.cong(List<&2, String>, Nat,
        ps => Http.hex.go(String.trim(Http.first(ps)), 0n),
        String.split(x, ';'),
        s <> String.split(ext, ';'),
        L1.split_cut(s, ';', ext, e))),
    Equal.sym(Nat, Http.hexlen(s), Http.hex.go(String.trim(s), 0n),
      Equal.trans(Nat,
        Http.hexlen(s),
        Http.hex.go(String.trim(Http.first(String.split(s, ';'))), 0n),
        Http.hex.go(String.trim(s), 0n),
        of_split(s),
        Equal.cong(List<&2, String>, Nat,
          ps => Http.hex.go(String.trim(Http.first(ps)), 0n),
          String.split(s, ';'), [s], L1.split_whole(s, ';', e)))))
