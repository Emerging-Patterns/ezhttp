# A header line is cut into its name and value by comparing the codes of its
# characters, and the cut is divide's at the first colon, for every line,
# whatever its characters are, octets that are no UTF-8 among them.
import Base
import ../src/http.bend as Http

# LAW: the cut at the first colon
law cut:
  for s: String
  {Http.colon.cut(s) == Http.divide(s, ":") : Http.Cut}
