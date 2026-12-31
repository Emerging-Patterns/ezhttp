# proofs of laws/ChunkedStateInPieces.bend
import Base
import ../src/chunkline.bend as Line
import ../laws/ChunkedStateInPieces.bend as Laws

def Laws.pieces_are_the_body(a, b, s):
  match a:
    case SNil{}:
      {==}
    case SCon{c, rest}:
      Laws.pieces_are_the_body(rest, b, Line.scan.octet(s, c))
