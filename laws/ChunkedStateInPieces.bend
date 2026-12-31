# Where a chunked body stands after its octets is the same however they are cut
# into pieces (src/chunkline.bend): the server walks each as it arrives.
import Base
import ../src/chunkline.bend as Line

# LAW: two pieces walked in turn leave what the two put together leave
law pieces_are_the_body:
  for a: String
  for +b: String
  for s: Line.Scan
  {Line.scan.text(b, Line.scan.text(a, s)) == Line.scan.text(a ++ b, s)
    : Line.Scan}
