# A message is framed by its chunks exactly when `chunked` is the last item of
# its Transfer-Encoding (RFC 9112 §6.3 item 4), read as one list over all the
# fields of that name (RFC 9110 §5.3): the item is the whole word, whatever
# its case, with nothing but spaces and tabs around it. So `xchunked`,
# `chunked;a=b`, `chunked, gzip` and a vertical tab before the word are some
# other coding, which makes a request bad
# (laws/RequestBodyNeverGuessed.bend) and lets a response run to the close
# (laws/HeadPlannedBeforeBody.bend). An empty item says nothing (RFC 9110
# §5.6.1.2). A reader that takes a message for chunked when the reader before
# it did not, or the other way, finds the next message somewhere else in the
# octets, and that is how a request is smuggled.
#
# A field's value is what follows its colon without the line's CR and the
# spaces and tabs around it, and nothing else is dropped. Content-Length and
# Connection are read from the same values.
import Base
import ../src/http.bend as Http
import ./defs/LastCoding.bend as D

# LAW (RFC 9112 §6.3 item 4): the item after the last comma of the last field
# decides alone, and only the word chunked is chunked
law last_item:
  for +ls: List<&2, String>
  for +vs: List<&2, String>
  for +v: String
  for +p: String
  for +x: String
  for +q: String
  for ev: {Http.head.values(ls, "transfer-encoding") == List.append(&2, String,
    vs, [v ++ SCon{',', p ++ (x ++ q)}]) : List<&2, String>}
  for +ep: {True{} == D.blanks(p) : Bool}
  for +ex: {True{} == D.item(x) : Bool}
  for +en: {False{} == String.is_empty(x) : Bool}
  for +eq: {True{} == D.blanks(q) : Bool}
  {Http.head.coding(ls) == D.named(String.eq(String.to_lower(x), "chunked"))
    : Http.Coding}

# LAW (RFC 9112 §6.3 item 4): so does the only item of the last field
law only_item:
  for +ls: List<&2, String>
  for +vs: List<&2, String>
  for +p: String
  for +x: String
  for +q: String
  for ev: {Http.head.values(ls, "transfer-encoding") == List.append(&2, String,
    vs, [p ++ (x ++ q)]) : List<&2, String>}
  for +ep: {True{} == D.blanks(p) : Bool}
  for +ex: {True{} == D.item(x) : Bool}
  for +en: {False{} == String.is_empty(x) : Bool}
  for +eq: {True{} == D.blanks(q) : Bool}
  {Http.head.coding(ls) == D.named(String.eq(String.to_lower(x), "chunked"))
    : Http.Coding}

# LAW (RFC 9110 §5.6.1.2): an empty item at the end changes nothing
law empty_item:
  for +ls: List<&2, String>
  for +vs: List<&2, String>
  for +v: String
  for +p: String
  for ev: {Http.head.values(ls, "transfer-encoding") == List.append(&2, String,
    vs, [v ++ SCon{',', p}]) : List<&2, String>}
  for +ep: {True{} == D.blanks(p) : Bool}
  {Http.head.coding(ls)
    == Http.coding.read(List.append(&2, String, vs, [v])) : Http.Coding}

# LAW: a message with no Transfer-Encoding field has no transfer coding
law no_field:
  for ls: List<&2, String>
  for e: {[] == Http.head.values(ls, "transfer-encoding") : List<&2, String>}
  {D.present(Http.head.coding(ls)) == False{} : Bool}

# LAW: one with such a field has, whatever the field holds
law some_field:
  for ls: List<&2, String>
  for +h: String
  for +t: List<&2, String>
  for e: {h <> t == Http.head.values(ls, "transfer-encoding")
    : List<&2, String>}
  {D.present(Http.head.coding(ls)) == True{} : Bool}

# LAW (RFC 9110 §5.5): a field's value loses the line's CR and the spaces and
# tabs around it
law value_trimmed:
  for +p: String
  for +x: String
  for +q: String
  for +ep: {True{} == D.blanks(p) : Bool}
  for +ex: {True{} == D.item(x) : Bool}
  for +en: {False{} == String.is_empty(x) : Bool}
  for +eq: {True{} == D.blanks(q) : Bool}
  {Http.field.value(p ++ (x ++ (q ++ "\r"))) == x : String}
