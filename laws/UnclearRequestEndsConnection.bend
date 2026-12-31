# A connection goes on only after a request that every reader takes to end in
# the same place. Whoever passed the request on may have read an unclear one
# otherwise, and then what it takes for the body, the server would take for
# the next request (RFC 9112 §11.2). So a request is answered and its
# connection ends when a line of its head ends in an LF without a CR (§2.2);
# when one of its header lines is not a name, a colon and a value
# (laws/HeaderLinesHaveNames.bend says which are); when it has more than one Content-Length, one
# beside a Transfer-Encoding, or more than one Transfer-Encoding (RFC 9112
# §6.3); when its Transfer-Encoding is anything but the word `chunked`; when a
# chunk's size line holds more than the size (§7.1.1); when a chunk is not
# followed by its CRLF; and when the last chunk is followed by trailer fields
# (§7.1.2). A request that is refused ends its connection too
# (laws/RequestsTakenInTurn.bend).
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ./defs/WhatFollows.bend as F

# LAW: when nothing is known of what is left, nothing comes after a request
law none_ends:
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for e: {None{} == Next.next.left(
    Http.head.values(Http.head.rest(ls), "transfer-encoding"),
    Http.head.values(Http.head.rest(ls), "content-length"), Next.next.most(),
    after) : Maybe<&2, String>}
  {Next.next.lined(before, ls, after) == Next.Ends{} : Next.Next}

# LAW: nor after a head that is not clear
law unclear_ends:
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for e: {False{} == Next.next.clear(before) : Bool}
  {Next.next.lined(before, ls, after) == Next.Ends{} : Next.Next}

# --- the head's lines ---

# LAW (RFC 9112 §2.2): a head with an LF that has no CR before it, anywhere,
# is not clear
law bare_lf:
  for +a: String
  for +c: Char
  for +b: String
  for e: {False{} == Char.is_eq(c, '\r') : Bool}
  {Next.next.clear(a ++ SCon{c, SCon{'\n', b}}) == False{} : Bool}

# LAW (RFC 9112 §5): nothing comes after a request with a header line that is
# not a name, a colon and a value, as it is refused
law unnamed_ends:
  for +raw: String
  for +before: String
  for +body: String
  for +start: String
  for +ls: List<&2, String>
  for ec: {Http.Cut{before, body}
    == Http.ask.open(Http.divide(raw, "\r\n\r\n")) : Http.Cut}
  for el: {start <> ls == String.lines(before) : List<&2, String>}
  for e: {Http.head.unnamed(ls) == True{} : Bool}
  {F.next(Step.step.asked(raw)) == Next.Ends{} : Next.Next}

# --- the framing fields ---

# LAW (RFC 9112 §6.3 item 5): with two Content-Lengths, alike or not, nothing
# is known of what is left
law two_lengths:
  for codings: List<&2, String>
  for n: String
  for m: String
  for ms: List<&2, String>
  for most: Nat
  for after: String
  {Next.next.left(codings, n <> m <> ms, most, after) == None{}
    : Maybe<&2, String>}

# LAW (RFC 9112 §6.3 item 3): nor with a Content-Length beside a
# Transfer-Encoding
law length_and_coding:
  for c: String
  for cs: List<&2, String>
  for n: String
  for ns: List<&2, String>
  for most: Nat
  for after: String
  {Next.next.left(c <> cs, n <> ns, most, after) == None{} : Maybe<&2, String>}

# LAW: nor with two Transfer-Encodings
law two_codings:
  for c: String
  for d: String
  for ds: List<&2, String>
  for lens: List<&2, String>
  for most: Nat
  for after: String
  {Next.next.left(c <> d <> ds, lens, most, after) == None{}
    : Maybe<&2, String>}

# LAW: nor with one that is not the word `chunked`, in any case
law other_coding:
  for +c: String
  for most: Nat
  for after: String
  for e: {False{} == String.eq(String.to_lower(c), "chunked") : Bool}
  {Next.next.left([c], [], most, after) == None{} : Maybe<&2, String>}

# --- a chunked body ---

# LAW (RFC 9112 §7.1.1): nor after a size line that is not a size alone
law size_alone:
  for +size: String
  for after: String
  for -more: String -> Maybe<&2, String>
  for e: {False{} == Next.next.plain(size) : Bool}
  {Next.next.sized(Http.Cut{size, after}, more) == None{} : Maybe<&2, String>}

# LAW (RFC 9112 §7.1): a size line with a character that is no hex digit, such
# as the `;` of an extension or a blank, is not a size alone
law size_digits:
  for +a: String
  for +c: Char
  for +b: String
  for +e: {False{} == Http.hex.digit(c) : Bool}
  {Next.next.plain(a ++ SCon{c, b}) == False{} : Bool}

# LAW (RFC 9112 §7.1): nor after a chunk with something other than a CRLF
# where its size says it ends
law chunk_torn:
  for +size: String
  for +n: Nat
  for +data: String
  for +after: String
  for -more: String -> Maybe<&2, String>
  for +ep: {True{} == Next.next.plain(size) : Bool}
  for +en: {1n+n == Http.hexlen(size) : Nat}
  for +ed: {1n+n == String.length(data) : Nat}
  for +e: {False{} == String.starts_with(after, "\r\n") : Bool}
  {Next.next.sized(Http.Cut{size, data ++ after}, more) == None{}
    : Maybe<&2, String>}

# LAW (RFC 9112 §7.1.2): nor after a last chunk that is not followed by a
# blank line
law last_trailed:
  for +size: String
  for +after: String
  for -more: String -> Maybe<&2, String>
  for +ep: {True{} == Next.next.plain(size) : Bool}
  for +en: {0n == Http.hexlen(size) : Nat}
  for +e: {False{} == String.starts_with(after, "\r\n") : Bool}
  {Next.next.sized(Http.Cut{size, after}, more) == None{} : Maybe<&2, String>}
