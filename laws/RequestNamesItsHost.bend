# For every request whose request line names HTTP/1.1, a head with no Host field
# is refused, `400`; and for every request, whatever its version, so is one with
# more than one Host field, or with one whose value is not a host and, if there
# is one, a port (RFC 9112 §3.2). Of two hosts, whatever passed the request on
# may have gone by another than the handler does.
#
# A Host value is empty, or a name and a port, or an address in brackets and a
# port (RFC 9110 §7.2, RFC 3986 §3.2.2, §3.2.3). A name is unreserved
# characters, sub-delims, and `%` before two hex digits; a port is a `:` and
# digits, or none, and may be left out; an address in brackets is hex digits,
# `:` and `.`, with one `:` at least. Which such texts are addresses is not
# looked into, and no `IPvFuture` is read, as none is defined.
#
# also rests on: laws/RequestLinesNotMisread.bend (what is said here of a
# head's lines holds of the request)
import Base
import ../src/http.bend as Http
import ../src/url.bend as Url
import ./defs/CharacterAbsent.bend as Absent
import ./defs/CharactersFrom.bend as From
import ./defs/HeadRefused.bend as R
import ./defs/HostCharacters.bend as Chars

# --- which version a request line names ---

# LAW (RFC 9112 §3): the version is the request line's third word, without the
# CR of its line end
law version_read:
  for +method: String
  for +target: String
  for +version: String
  for +em: {True{} == Absent.avoids(method, ' ') : Bool}
  for +et: {True{} == Absent.avoids(target, ' ') : Bool}
  for +ev: {True{} == Absent.avoids(version, ' ') : Bool}
  for +er: {True{} == Absent.avoids(version, '\r') : Bool}
  {Http.version.of(method ++ SCon{' ', target ++ SCon{' ', version ++ "\r"}})
    == version : String}

# LAW (RFC 9112 §3): or as it is, on a line that ends the head
law version_read_last:
  for +method: String
  for +target: String
  for +version: String
  for +em: {True{} == Absent.avoids(method, ' ') : Bool}
  for +et: {True{} == Absent.avoids(target, ' ') : Bool}
  for +ev: {True{} == Absent.avoids(version, ' ') : Bool}
  for +er: {True{} == Absent.avoids(version, '\r') : Bool}
  {Http.version.of(method ++ SCon{' ', target ++ SCon{' ', version}})
    == version : String}

# --- which characters a name is made of ---

# LAW (RFC 3986 §2.2, §2.3): a character is one a name may hold, told by its
# code, exactly when it is one of those written out in http.host.plain
law name_chars:
  for c: Char
  {Http.host.plain.has(c) == Url.holds(Http.host.plain(), c) : Bool}

# --- which heads are refused ---

# LAW (RFC 9112 §3.2): an HTTP/1.1 request with no Host
law host_missing:
  for +start: String
  for +ls: List<&2, String>
  for ev: {"HTTP/1.1" == Http.version.of(start) : String}
  for eh: {[] == Http.head.values(ls, "host") : List<&2, String>}
  {R.refused(Http.head.fault.lines(start <> ls)) == True{} : Bool}

# LAW (RFC 9112 §3.2): a request with two Host fields or more, alike or not
law host_twice:
  for +start: String
  for +ls: List<&2, String>
  for +a: String
  for +b: String
  for +more: List<&2, String>
  for eh: {a <> b <> more == Http.head.values(ls, "host") : List<&2, String>}
  {R.refused(Http.head.fault.lines(start <> ls)) == True{} : Bool}

# LAW (RFC 9112 §3.2): a request whose Host is not a host and a port
law host_invalid:
  for +start: String
  for +ls: List<&2, String>
  for +v: String
  for eh: {[v] == Http.head.values(ls, "host") : List<&2, String>}
  for ev: {False{} == Http.host.ok(v) : Bool}
  {R.refused(Http.head.fault.lines(start <> ls)) == True{} : Bool}

# LAW: a head with one Host that is one is refused for nothing here
law host_one:
  for +start: String
  for +ls: List<&2, String>
  for +v: String
  for eh: {[v] == Http.head.values(ls, "host") : List<&2, String>}
  for ev: {True{} == Http.host.ok(v) : Bool}
  {Http.host.fault(Http.version.of(start), Http.head.values(ls, "host"))
    == None{} : Maybe<&2, String>}

# LAW: nor is a request of another version, such as HTTP/1.0, with none
law host_none_older:
  for +start: String
  for +ls: List<&2, String>
  for eh: {[] == Http.head.values(ls, "host") : List<&2, String>}
  for ev: {False{} == String.eq(Http.version.of(start), "HTTP/1.1") : Bool}
  {Http.host.fault(Http.version.of(start), Http.head.values(ls, "host"))
    == None{} : Maybe<&2, String>}

# LAW: a head is refused for a line with no name
# (laws/HeaderLinesHaveNames.bend), its Host, its
# Transfer-Encoding (laws/RequestBodyNeverGuessed.bend), or its request line
# (laws/RequestLineIsThreeWords.bend), and nothing else
law lines_sound:
  for +start: String
  for +ls: List<&2, String>
  for es: {False{} == Http.head.unnamed(ls) : Bool}
  for eh: {None{} == Http.host.fault(Http.version.of(start),
    Http.head.values(ls, "host")) : Maybe<&2, String>}
  for et: {False{} == Bool.and(String.eq(Http.version.of(start), "HTTP/1.0"),
    Http.coding.any(Http.head.coding(ls))) : Bool}
  for el: {True{} == Http.line.ok(start) : Bool}
  for ec: {False{} == Nat.is_lt(1n, Http.coding.count(Http.head.values(ls,
    "transfer-encoding"))) : Bool}
  {Http.head.fault.lines(start <> ls) == None{} : Maybe<&2, String>}

# --- what is a host and a port ---

# LAW (RFC 3986 §3.2.2): a name, or nothing
law ok_name:
  for +n: String
  for +e: {True{} == From.only(n, Chars.name()) : Bool}
  {Http.host.ok(n) == True{} : Bool}

# LAW (RFC 3986 §3.2.3): a name and a port, which may be empty
law ok_name_port:
  for +n: String
  for +port: String
  for +e: {True{} == From.only(n, Chars.name()) : Bool}
  for +ep: {True{} == From.only(port, Chars.digits()) : Bool}
  {Http.host.ok(n ++ SCon{':', port}) == True{} : Bool}

# LAW (RFC 3986 §3.2.3): what follows a name's `:` is no port if it is not all
# digits
law bad_port:
  for +n: String
  for +port: String
  for +e: {True{} == From.only(n, Chars.name()) : Bool}
  for +ep: {False{} == From.only(port, Chars.digits()) : Bool}
  {Http.host.ok(n ++ SCon{':', port}) == False{} : Bool}

# LAW (RFC 3986 §2.1): `%` and two hex digits stand for one character of a name
law name_percent:
  for +a: Char
  for +b: Char
  for +t: String
  for ea: {False{} == Absent.avoids(Chars.hex(), a) : Bool}
  for eb: {False{} == Absent.avoids(Chars.hex(), b) : Bool}
  {Http.host.name(SCon{'%', SCon{a, SCon{b, t}}}, 0n) == Http.host.name(t, 0n)
    : Bool}

# LAW (RFC 3986 §2.1): `%` with no two hex digits after it is in no host
law bad_percent:
  for +a: Char
  for +b: Char
  for +t: String
  for e: {True{} == Bool.or(Absent.avoids(Chars.hex(), a),
    Absent.avoids(Chars.hex(), b)) : Bool}
  {Http.host.name(SCon{'%', SCon{a, SCon{b, t}}}, 0n) == False{} : Bool}

# LAW (RFC 3986 §2.1): nor is one the value ends before them
law bad_percent_end:
  for +a: Char
  {Http.host.name(SCon{'%', SCon{a, SNil{}}}, 0n) == False{} : Bool}

# LAW (RFC 3986 §3.2.2): an IPv6 address in brackets, and a port if there is one
law ok_six:
  for +a: String
  for +b: String
  for +ea: {True{} == From.only(a, Chars.six()) : Bool}
  for +eb: {True{} == From.only(b, Chars.six()) : Bool}
  {Http.host.ok(SCon{'[', a ++ SCon{':', b ++ "]"}}) == True{} : Bool}

# LAW (RFC 3986 §3.2.2, §3.2.3): the same with a port
law ok_six_port:
  for +a: String
  for +b: String
  for +port: String
  for +ea: {True{} == From.only(a, Chars.six()) : Bool}
  for +eb: {True{} == From.only(b, Chars.six()) : Bool}
  for +ep: {True{} == From.only(port, Chars.digits()) : Bool}
  {Http.host.ok(SCon{'[', a ++ SCon{':', b ++ "]:" ++ port}}) == True{} : Bool}

# LAW (RFC 3986 §3.2.2): a `[` with no `]` after it opens no address
law bad_six_open:
  for +t: String
  for +e: {True{} == Absent.avoids(t, ']') : Bool}
  {Http.host.ok(SCon{'[', t}) == False{} : Bool}

# LAW (RFC 3986 §3.2.2): nor do brackets with no `:` between them
law bad_six_plain:
  for +a: String
  for +rest: String
  for +e: {True{} == Absent.avoids(a, ']') : Bool}
  for +ec: {True{} == Absent.avoids(a, ':') : Bool}
  {Http.host.ok(SCon{'[', a ++ SCon{']', rest}}) == False{} : Bool}

# LAW (RFC 3986 §3.2.3): after a `]` comes a port, and nothing else
law bad_six_rest:
  for +a: String
  for +c: Char
  for +rest: String
  for +e: {True{} == Absent.avoids(a, ']') : Bool}
  for ec: {False{} == Char.is_eq(c, ':') : Bool}
  {Http.host.ok(SCon{'[', a ++ SCon{']', SCon{c, rest}}}) == False{} : Bool}

# LAW (RFC 3986 §3.2.3): which is all digits
law bad_six_port:
  for +a: String
  for +port: String
  for +e: {True{} == Absent.avoids(a, ']') : Bool}
  for ep: {False{} == From.only(port, Chars.digits()) : Bool}
  {Http.host.ok(SCon{'[', a ++ SCon{']', SCon{':', port}}}) == False{} : Bool}

# LAW (RFC 3986 §3.2.2): a character that is none of a host's, such as `/`, `@`,
# a space or one outside ASCII, is in no Host value, wherever it stands
law bad_char:
  for +a: String
  for +c: Char
  for +b: String
  for +e: {True{} == Absent.avoids(Chars.any(), c) : Bool}
  {Http.host.ok(a ++ SCon{c, b}) == False{} : Bool}

# LAW (RFC 3986 §3.2.2): and a bracket is in no name
law bad_name_char:
  for +a: String
  for +c: Char
  for +b: String
  for +hex: Nat
  for +e: {True{} == Bool.or(Char.is_eq(c, '['), Char.is_eq(c, ']')) : Bool}
  {Http.host.name(a ++ SCon{c, b}, hex) == False{} : Bool}
