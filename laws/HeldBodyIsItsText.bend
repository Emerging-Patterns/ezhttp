# For every body, its text (`held.text`) is its octets decoded as UTF-8
# (laws/Utf8DecodesWithReplacement.bend), and reading it leaves the octets as
# they are.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/held.bend as Held
import ../src/qs.bend as Qs

# LAW: a body's text, and the body
law held_text:
  for body: Bytes.Bytes
  {Held.held.text(body) == (body, Qs.octets.text(Bytes.to_string(body)))
    : Bytes.Bytes & String}
