# proofs of laws/RequestNamesItsHost.bend
import Base
import ../src/http.bend as Http
import ../src/safe.bend as Safe
import ../src/url.bend as Url
import ../laws/RequestNamesItsHost.bend as Laws
import ../laws/SplitAtCharacter.bend as Split
import ../laws/defs/CharacterAbsent.bend as Absent
import ../laws/defs/CharactersFrom.bend as From
import ../laws/defs/HeadRefused.bend as R
import ../laws/defs/HostCharacters.bend as Chars
import ./SplitAtCharacter.bend as PSplit
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/EqualMeansOne.bend as One
import ./lemmas/HeadRefusals.bend as Ref
import ./lemmas/HostPlain.bend as Plain
import ./lemmas/SafeText.bend as M2

def Laws.name_chars(c):
  Plain.has_is(c)

# --- which version a request line names ---

law flip:
  for +a: Bool
  for +b: Bool
  for e: {b == a : Bool}
  {a == b : Bool}

def flip(a, b, e):
  Equal.sym(Bool, b, a, e)

# the third word of a line of three
law third_word:
  for +m: String
  for +t: String
  for +v: String
  for +em: {Absent.avoids(m, ' ') == True{} : Bool}
  for +et: {Absent.avoids(t, ' ') == True{} : Bool}
  for +ev: {Absent.avoids(v, ' ') == True{} : Bool}
  {Http.third(String.split(m ++ SCon{' ', t ++ SCon{' ', v}}, ' ')) == v
    : String}

def third_word(m, t, v, em, et, ev):
  +r = t ++ SCon{' ', v}
  %Equal.sym(List<&2, String>, String.split(m ++ SCon{' ', r}, ' '),
    m <> String.split(r, ' '), Split.split_cut(m, ' ', r, em))
    : {Http.third(_) == v : String}
  %Equal.sym(List<&2, String>, String.split(r, ' '), t <> String.split(v, ' '),
    Split.split_cut(t, ' ', v, et)) : {Http.second(_) == v : String}
  %Equal.sym(List<&2, String>, String.split(v, ' '), [v],
    Split.split_whole(v, ' ', ev)) : {Http.second(t <> _) == v : String}
  {==}

# a CR at the end is no space
law cr_no_space:
  for v: String
  for +e: {Absent.avoids(v, ' ') == True{} : Bool}
  {Absent.avoids(v ++ "\r", ' ') == True{} : Bool}

def cr_no_space(v, e):
  match v:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      +here = Bool.not(Char.is_eq(h, ' '))
      %Equal.sym(Bool, here, True{},
        M1.eq.and.left(here, Absent.avoids(t, ' '), e))
        : {Bool.and(_, Absent.avoids(t ++ "\r", ' ')) == True{} : Bool}
      cr_no_space(t, M1.eq.and.right(here, Absent.avoids(t, ' '), e))

def Laws.version_read(method, target, version, em, et, ev, er):
  +line = method ++ SCon{' ', target ++ SCon{' ', version ++ "\r"}}
  %Equal.sym(String, Http.third(String.split(line, ' ')), version ++ "\r",
    third_word(method, target, version ++ "\r", flip(Absent.avoids(method, ' '),
      True{}, em), flip(Absent.avoids(target, ' '), True{}, et),
      cr_no_space(version, flip(Absent.avoids(version, ' '), True{}, ev))))
    : {Http.first(String.split(_, '\r')) == version : String}
  %Equal.sym(List<&2, String>, String.split(version ++ "\r", '\r'),
    version <> [""], Split.split_cut(version, '\r', "",
      flip(Absent.avoids(version, '\r'), True{}, er)))
    : {Http.first(_) == version : String}
  {==}

def Laws.version_read_last(method, target, version, em, et, ev, er):
  +line = method ++ SCon{' ', target ++ SCon{' ', version}}
  %Equal.sym(String, Http.third(String.split(line, ' ')), version,
    third_word(method, target, version, flip(Absent.avoids(method, ' '), True{},
      em), flip(Absent.avoids(target, ' '), True{}, et),
      flip(Absent.avoids(version, ' '), True{}, ev)))
    : {Http.first(String.split(_, '\r')) == version : String}
  %Equal.sym(List<&2, String>, String.split(version, '\r'), [version],
    Split.split_whole(version, '\r',
      flip(Absent.avoids(version, '\r'), True{}, er)))
    : {Http.first(_) == version : String}
  {==}

# --- which heads are refused ---

# what is wrong with its Host refuses a head
law host_refuses:
  for +start: String
  for +ls: List<&2, String>
  for e: {R.refused(Http.host.fault(Http.version.of(start),
    Http.head.values(ls, "host"))) == True{} : Bool}
  {R.refused(Http.head.fault.lines(start <> ls)) == True{} : Bool}

def host_refuses(start, ls, e):
  +v = Http.version.of(start)
  +te = Http.head.fault.more(String.split(start, ' '), v, ls)
  Ref.refused_or(Http.fault.when(Http.head.unnamed(ls),
    "a header line is not a name, a colon and a value"),
    Http.fault.or(Http.host.fault(v, Http.head.values(ls, "host")), _v => te),
    Ref.refused_here(Http.host.fault(v, Http.head.values(ls, "host")), te, e))

# an HTTP/1.1 head with no Host has that wrong with it
law missing:
  for +start: String
  for +ls: List<&2, String>
  for ev: {"HTTP/1.1" == Http.version.of(start) : String}
  for eh: {[] == Http.head.values(ls, "host") : List<&2, String>}
  {R.refused(Http.host.fault(Http.version.of(start), Http.head.values(ls,
    "host"))) == True{} : Bool}

def missing(start, ls, ev, eh):
  %eh : {R.refused(Http.host.fault(Http.version.of(start), _)) == True{} : Bool}
  %ev : {R.refused(Http.host.fault(_, [])) == True{} : Bool}
  {==}

def Laws.host_missing(start, ls, ev, eh):
  host_refuses(start, ls, missing(start, ls, ev, eh))

def Laws.host_twice(start, ls, a, b, more, eh):
  host_refuses(start, ls, Equal.cong(List<&2, String>, Bool,
    x => R.refused(Http.host.fault(Http.version.of(start), x)),
    Http.head.values(ls, "host"), a <> b <> more,
    Equal.sym(List<&2, String>, a <> b <> more, Http.head.values(ls, "host"),
      eh)))

def Laws.host_invalid(start, ls, v, eh, ev):
  host_refuses(start, ls, Equal.trans(Bool,
    R.refused(Http.host.fault(Http.version.of(start), Http.head.values(ls,
      "host"))),
    R.refused(Http.host.fault(Http.version.of(start), [v])), True{},
    Equal.cong(List<&2, String>, Bool,
      x => R.refused(Http.host.fault(Http.version.of(start), x)),
      Http.head.values(ls, "host"), [v],
      Equal.sym(List<&2, String>, [v], Http.head.values(ls, "host"), eh)),
    Equal.cong(Bool, Bool, b => R.refused(Http.fault.when(Bool.not(b),
      "the Host is not a valid host and port")), Http.host.ok(v), False{},
      Equal.sym(Bool, False{}, Http.host.ok(v), ev))))

def Laws.host_one(start, _ls, v, eh, ev):
  %eh : {Http.host.fault(Http.version.of(start), _) == None{}
    : Maybe<&2, String>}
  %ev : {Http.fault.when(Bool.not(_), "the Host is not a valid host and port")
    == None{} : Maybe<&2, String>}
  {==}

def Laws.host_none_older(start, _ls, eh, ev):
  %eh : {Http.host.fault(Http.version.of(start), _) == None{}
    : Maybe<&2, String>}
  %ev : {Http.fault.when(_, "the request has no Host") == None{}
    : Maybe<&2, String>}
  {==}

# a Transfer-Encoding that is not there, or not in HTTP/1.0, is no fault
law no_coding:
  for old: Bool
  for +ls: List<&2, String>
  for e: {False{} == Bool.and(old, Http.coding.any(Http.head.coding(ls))) : Bool}
  {Http.coding.fault(old, ls) == None{} : Maybe<&2, String>}

def no_coding(old, ls, e):
  match old:
    case False{}:
      {==}
    case True{}:
      %e : {Http.fault.when(_, "an HTTP/1.0 request has a Transfer-Encoding")
        == None{} : Maybe<&2, String>}
      {==}

# nor is there more wrong with a head of three words and one coding at most
law no_more:
  for +start: String
  for +v: String
  for +ls: List<&2, String>
  for et: {False{} == Bool.and(String.eq(v, "HTTP/1.0"),
    Http.coding.any(Http.head.coding(ls))) : Bool}
  for el: {True{} == Http.line.ok(start) : Bool}
  for ec: {False{} == Nat.is_lt(1n, Http.coding.count(Http.head.values(ls,
    "transfer-encoding"))) : Bool}
  {Http.head.fault.more(String.split(start, ' '), v, ls) == None{} : Maybe<&2, String>}

def no_more(start, v, ls, et, el, ec):
  +many = {Nat.is_lt(1n, Http.coding.count(Http.head.values(ls,
    "transfer-encoding"))) : Bool}
  +words = {"the request line is not a method, a target and an HTTP/1 version"
    : String}
  +beside = {"Transfer-Encoding has a coding beside chunked" : String}
  +old = Http.coding.fault(String.eq(v, "HTTP/1.0"), ls)
  %Equal.sym(Maybe<&2, String>, old, None{},
    no_coding(String.eq(v, "HTTP/1.0"), ls, et)) :
    {Http.fault.or(_, _u => Http.fault.or(Http.fault.when(
      Bool.not(Http.line.ok(start)), words), _v => Http.fault.when(many,
      beside))) == None{} : Maybe<&2, String>}
  %el : {Http.fault.or(Http.fault.when(Bool.not(_), words),
    _v => Http.fault.when(many, beside)) == None{} : Maybe<&2, String>}
  %ec : {Http.fault.when(_, beside) == None{} : Maybe<&2, String>}
  {==}

def Laws.lines_sound(start, ls, es, eh, et, el, ec):
  +v = Http.version.of(start)
  +te = Http.head.fault.more(String.split(start, ' '), v, ls)
  %es : {Http.fault.or(Http.fault.when(_,
    "a header line is not a name, a colon and a value"),
    _u => Http.fault.or(Http.host.fault(v, Http.head.values(ls, "host")),
      _v => te)) == None{} : Maybe<&2, String>}
  %eh : {Http.fault.or(_, _v => te) == None{} : Maybe<&2, String>}
  no_more(start, v, ls, et, el, ec)

# --- which characters are which ---

# no bit is its own opposite
law both:
  for x: Bool
  for e: {x == Bool.not(x) : Bool}
  {True{} == False{} : Bool}

def both(x, e):
  match x:
    case True{}:
      e
    case False{}:
      Equal.sym(Bool, False{}, True{}, e)

# two characters, one in a set and one not, are two
law apart.of:
  for +set: String
  for +a: Char
  for +b: Char
  for +x: Bool
  for k: Bool
  for ek: {Char.is_eq(a, b) == k : Bool}
  for ea: {Absent.avoids(set, a) == x : Bool}
  for eb: {Absent.avoids(set, b) == Bool.not(x) : Bool}
  {k == False{} : Bool}

def apart.of(set, a, b, x, k, ek, ea, eb):
  match k:
    case False{}:
      {==}
    case True{}:
      both(x, Equal.trans(Bool, x, Absent.avoids(set, a), Bool.not(x),
        Equal.sym(Bool, Absent.avoids(set, a), x, ea),
        Equal.trans(Bool, Absent.avoids(set, a), Absent.avoids(set, b),
          Bool.not(x),
          Equal.cong(Char, Bool, c => Absent.avoids(set, c), a, b,
            One.char_eq_true(a, b, ek)), eb)))

law apart:
  for +set: String
  for +a: Char
  for +b: Char
  for +x: Bool
  for ea: {Absent.avoids(set, a) == x : Bool}
  for eb: {Absent.avoids(set, b) == Bool.not(x) : Bool}
  {Char.is_eq(a, b) == False{} : Bool}

def apart(set, a, b, x, ea, eb):
  apart.of(set, a, b, x, Char.is_eq(a, b), {==}, ea, eb)

law or_is:
  for k: Bool
  for a: Bool
  for b: Bool
  for e: {a == Bool.not(b) : Bool}
  {Bool.or(k, a) == Bool.not(Bool.and(Bool.not(k), b)) : Bool}

def or_is(k, a, b, e):
  match k:
    case True{}:
      {==}
    case False{}:
      e

# to hold a character is not to avoid it
law holds_is:
  for s: String
  for +c: Char
  {Url.holds(s, c) == Bool.not(Absent.avoids(s, c)) : Bool}

def holds_is(s, c):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      or_is(Char.is_eq(h, c), Url.holds(t, c), Absent.avoids(t, c),
        holds_is(t, c))

law holds_yes:
  for +s: String
  for +c: Char
  for e: {Absent.avoids(s, c) == False{} : Bool}
  {Url.holds(s, c) == True{} : Bool}

def holds_yes(s, c, e):
  Equal.trans(Bool, Url.holds(s, c), Bool.not(Absent.avoids(s, c)), True{},
    holds_is(s, c), Equal.cong(Bool, Bool, b => Bool.not(b),
      Absent.avoids(s, c), False{}, e))

law holds_no:
  for +s: String
  for +c: Char
  for e: {Absent.avoids(s, c) == True{} : Bool}
  {Url.holds(s, c) == False{} : Bool}

def holds_no(s, c, e):
  Equal.trans(Bool, Url.holds(s, c), Bool.not(Absent.avoids(s, c)), False{},
    holds_is(s, c), Equal.cong(Bool, Bool, b => Bool.not(b),
      Absent.avoids(s, c), True{}, e))

# a text made of a set avoids what the set avoids
law sub:
  for s: String
  for +set: String
  for +c: Char
  for +eo: {From.only(s, set) == True{} : Bool}
  for +ea: {Absent.avoids(set, c) == True{} : Bool}
  {Absent.avoids(s, c) == True{} : Bool}

def sub(s, set, c, eo, ea):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      +here = Bool.not(Absent.avoids(set, h))
      %Equal.sym(Bool, Char.is_eq(h, c), False{}, apart(set, h, c, False{},
        M1.eq.not.true(Absent.avoids(set, h),
          M1.eq.and.left(here, From.only(t, set), eo)), ea))
        : {Bool.and(Bool.not(_), Absent.avoids(t, c)) == True{} : Bool}
      sub(t, set, c, M1.eq.and.right(here, From.only(t, set), eo), ea)

# what a text made of a set says of its first character, and of the rest
law first_in:
  for +h: Char
  for +t: String
  for +set: String
  for e: {From.only(SCon{h, t}, set) == True{} : Bool}
  {Absent.avoids(set, h) == False{} : Bool}

def first_in(h, t, set, e):
  M1.eq.not.true(Absent.avoids(set, h),
    M1.eq.and.left(Bool.not(Absent.avoids(set, h)), From.only(t, set), e))

law rest_in:
  for +h: Char
  for +t: String
  for +set: String
  for e: {From.only(SCon{h, t}, set) == True{} : Bool}
  {From.only(t, set) == True{} : Bool}

def rest_in(h, t, set, e):
  M1.eq.and.right(Bool.not(Absent.avoids(set, h)), From.only(t, set), e)

# a name's character is plain
law char_plain:
  for +h: Char
  for +e: {Absent.avoids(Chars.name(), h) == False{} : Bool}
  {Http.host.char(h) == Http.Plain{} : Http.HostChar}

def char_plain(h, e):
  %Equal.sym(Bool, Http.host.plain.has(h), Url.holds(Http.host.plain(), h),
    Plain.has_is(h))
    : {Http.host.char.of(Char.is_eq(h, '%'), Char.is_eq(h, ':'), _)
      == Http.Plain{} : Http.HostChar}
  %Equal.sym(Bool, Char.is_eq(h, '%'), False{},
    apart(Chars.name(), h, '%', False{}, e, {==}))
    : {Http.host.char.of(_, Char.is_eq(h, ':'), Url.holds(Http.host.plain(), h))
      == Http.Plain{} : Http.HostChar}
  %Equal.sym(Bool, Char.is_eq(h, ':'), False{},
    apart(Chars.name(), h, ':', False{}, e, {==}))
    : {Http.host.char.of(False{}, _, Url.holds(Http.host.plain(), h))
      == Http.Plain{} : Http.HostChar}
  %Equal.sym(Bool, Url.holds(Http.host.plain(), h), True{},
    holds_yes(Http.host.plain(), h, e))
    : {Http.host.char.of(False{}, False{}, _) == Http.Plain{} : Http.HostChar}
  {==}

# a character that is none of a host's is alien
law char_alien:
  for +c: Char
  for +e: {Absent.avoids(Chars.any(), c) == True{} : Bool}
  {Http.host.char(c) == Http.Alien{} : Http.HostChar}

def char_alien(c, e):
  %Equal.sym(Bool, Http.host.plain.has(c), Url.holds(Http.host.plain(), c),
    Plain.has_is(c))
    : {Http.host.char.of(Char.is_eq(c, '%'), Char.is_eq(c, ':'), _)
      == Http.Alien{} : Http.HostChar}
  %Equal.sym(Bool, Char.is_eq(c, '%'), False{},
    apart(Chars.any(), c, '%', True{}, e, {==}))
    : {Http.host.char.of(_, Char.is_eq(c, ':'), Url.holds(Http.host.plain(), c))
      == Http.Alien{} : Http.HostChar}
  %Equal.sym(Bool, Char.is_eq(c, ':'), False{},
    apart(Chars.any(), c, ':', True{}, e, {==}))
    : {Http.host.char.of(False{}, _, Url.holds(Http.host.plain(), c))
      == Http.Alien{} : Http.HostChar}
  %Equal.sym(Bool, Url.holds(Http.host.plain(), c), False{},
    holds_no(Http.host.plain(), c,
      sub(Http.host.plain(), Chars.any(), c, {==}, e)))
    : {Http.host.char.of(False{}, False{}, _) == Http.Alien{} : Http.HostChar}
  {==}

# --- what is a host and a port ---

# a name's characters are read past
law name_past:
  for n: String
  for +x: String
  for +e: {From.only(n, Chars.name()) == True{} : Bool}
  {Http.host.name(n ++ x, 0n) == Http.host.name(x, 0n) : Bool}

def name_past(n, x, e):
  match n:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %Equal.sym(Http.HostChar, Http.host.char(h), Http.Plain{},
        char_plain(h, first_in(h, t, Chars.name(), e)))
        : {Http.host.name.step(_, k => Http.host.name(t ++ x, k),
          _u => Http.host.digits(t ++ x)) == Http.host.name(x, 0n) : Bool}
      name_past(t, x, rest_in(h, t, Chars.name(), e))

law name_all:
  for n: String
  for +e: {From.only(n, Chars.name()) == True{} : Bool}
  {Http.host.name(n, 0n) == True{} : Bool}

def name_all(n, e):
  match n:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %Equal.sym(Http.HostChar, Http.host.char(h), Http.Plain{},
        char_plain(h, first_in(h, t, Chars.name(), e)))
        : {Http.host.name.step(_, k => Http.host.name(t, k),
          _u => Http.host.digits(t)) == True{} : Bool}
      name_all(t, rest_in(h, t, Chars.name(), e))

# a value that opens with a name's character is a name
law ok_is_name:
  for +h: Char
  for +t: String
  for e: {Absent.avoids(Chars.name(), h) == False{} : Bool}
  {Http.host.ok(SCon{h, t}) == Http.host.name(SCon{h, t}, 0n) : Bool}

def ok_is_name(h, t, e):
  Equal.cong(Bool, Bool, b => Http.host.ok.at(b, h, t), Char.is_eq(h, '['),
    False{}, apart(Chars.name(), h, '[', False{}, e, {==}))

def Laws.ok_name(n, e):
  match n:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      +E = Equal.sym(Bool, True{}, From.only(SCon{h, t}, Chars.name()), e)
      Equal.trans(Bool, Http.host.ok(SCon{h, t}),
        Http.host.name(SCon{h, t}, 0n), True{},
        ok_is_name(h, t, first_in(h, t, Chars.name(), E)),
        name_all(SCon{h, t}, E))

# a name and a port are a host's as the port is one
law name_port:
  for +n: String
  for +port: String
  for +e: {From.only(n, Chars.name()) == True{} : Bool}
  {Http.host.ok(n ++ SCon{':', port}) == Http.host.digits(port) : Bool}

def name_port(n, port, e):
  match n:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(Bool, Http.host.ok(SCon{h, t ++ SCon{':', port}}),
        Http.host.name(SCon{h, t ++ SCon{':', port}}, 0n),
        Http.host.digits(port),
        ok_is_name(h, t ++ SCon{':', port}, first_in(h, t, Chars.name(), e)),
        name_past(SCon{h, t}, SCon{':', port}, e))

law step_is:
  for a: Bool
  for r: Bool
  {Safe.all.step(a, _u => r) == Bool.and(a, r) : Bool}

def step_is(a, r):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

law step_and:
  for +a: Bool
  for +b: Bool
  for +r: Bool
  for e: {a == b : Bool}
  {Safe.all.step(a, _u => r) == Bool.and(b, r) : Bool}

def step_and(a, b, r, e):
  %e : {Safe.all.step(a, _u => r) == Bool.and(_, r) : Bool}
  step_is(a, r)

# a port is one when it is all digits
law digits_is:
  for port: String
  {Http.host.digits(port) == From.only(port, Chars.digits()) : Bool}

def digits_is(port):
  match port:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(Bool, Http.host.digits(SCon{h, t}),
        Safe.all.step(Url.holds(Chars.digits(), h),
          _u => From.only(t, Chars.digits())),
        From.only(SCon{h, t}, Chars.digits()),
        Equal.cong(Bool, Bool,
          b => Safe.all.step(Url.holds(Chars.digits(), h), _u => b),
          Http.host.digits(t), From.only(t, Chars.digits()), digits_is(t)),
        step_and(Url.holds(Chars.digits(), h),
          Bool.not(Absent.avoids(Chars.digits(), h)),
          From.only(t, Chars.digits()), holds_is(Chars.digits(), h)))

def Laws.ok_name_port(n, port, e, ep):
  Equal.trans(Bool, Http.host.ok(n ++ SCon{':', port}), Http.host.digits(port),
    True{}, name_port(n, port, flip(From.only(n, Chars.name()), True{}, e)),
    Equal.trans(Bool, Http.host.digits(port), From.only(port, Chars.digits()),
      True{}, digits_is(port),
      flip(From.only(port, Chars.digits()), True{}, ep)))

def Laws.bad_port(n, port, e, ep):
  Equal.trans(Bool, Http.host.ok(n ++ SCon{':', port}), Http.host.digits(port),
    False{}, name_port(n, port, flip(From.only(n, Chars.name()), True{}, e)),
    Equal.trans(Bool, Http.host.digits(port), From.only(port, Chars.digits()),
      False{}, digits_is(port),
      flip(From.only(port, Chars.digits()), False{}, ep)))

def Laws.name_percent(a, b, t, ea, eb):
  %Equal.sym(Bool, Url.holds(Chars.hex(), a), True{}, holds_yes(Chars.hex(), a,
    flip(Absent.avoids(Chars.hex(), a), False{}, ea)))
    : {Safe.all.step(_, _u => Http.host.name(SCon{b, t}, 1n))
      == Http.host.name(t, 0n) : Bool}
  %Equal.sym(Bool, Url.holds(Chars.hex(), b), True{}, holds_yes(Chars.hex(), b,
    flip(Absent.avoids(Chars.hex(), b), False{}, eb)))
    : {Safe.all.step(_, _u => Http.host.name(t, 0n)) == Http.host.name(t, 0n)
      : Bool}
  {==}

law neither:
  for x: Bool
  for y: Bool
  for ea: {True{} == Bool.not(x) : Bool}
  for eb: {True{} == Bool.not(y) : Bool}
  for e: {True{} == Bool.or(x, y) : Bool}
  {True{} == False{} : Bool}

def neither(x, y, ea, eb, e):
  match x y:
    case False{} False{}:
      e
    case True{} _:
      ea
    case False{} True{}:
      eb

law not_both:
  for a: Bool
  for b: Bool
  for +x: Bool
  for +y: Bool
  for r: Bool
  for ea: {a == Bool.not(x) : Bool}
  for eb: {b == Bool.not(y) : Bool}
  for e: {True{} == Bool.or(x, y) : Bool}
  {Safe.all.step(a, _u => Safe.all.step(b, _v => r)) == False{} : Bool}

def not_both(a, b, x, y, r, ea, eb, e):
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      M1.eq.bit.absurd(&2, {r == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, neither(x, y, ea, eb, e)))

def Laws.bad_percent(a, b, t, e):
  not_both(Url.holds(Chars.hex(), a), Url.holds(Chars.hex(), b),
    Absent.avoids(Chars.hex(), a), Absent.avoids(Chars.hex(), b),
    Http.host.name(t, 0n), holds_is(Chars.hex(), a), holds_is(Chars.hex(), b), e)

def Laws.bad_percent_end(a):
  M2.step_false(Url.holds(Chars.hex(), a), False{}, {==})

# --- an address in brackets ---

# an address's characters are read past, up to what is an end whatever came
# before it
law six_past:
  for a: String
  for +x: String
  for +colon: Bool
  for +e: {From.only(a, Chars.six()) == True{} : Bool}
  for ex: @k: Bool -> {Http.host.six(x, k) == True{} : Bool}
  {Http.host.six(a ++ x, colon) == True{} : Bool}

def six_past(a, x, colon, e, ex):
  match a:
    case SNil{}:
      ex(colon)
    case SCon{+h, +t}:
      +in = first_in(h, t, Chars.six(), e)
      +next = Bool.or(colon, Char.is_eq(h, ':'))
      %Equal.sym(Bool, Char.is_eq(h, ']'), False{},
        apart(Chars.six(), h, ']', False{}, in, {==}))
        : {Http.host.six.step(_, Url.v6.char(h),
          _u => Bool.and(colon, Http.host.port(t ++ x)),
          _v => Http.host.six(t ++ x, next)) == True{} : Bool}
      %Equal.sym(Bool, Url.v6.char(h), True{}, holds_yes(Chars.six(), h, in))
        : {Http.host.six.step(False{}, _,
          _u => Bool.and(colon, Http.host.port(t ++ x)),
          _v => Http.host.six(t ++ x, next)) == True{} : Bool}
      six_past(t, x, next, rest_in(h, t, Chars.six(), e), ex)

# past its colon, up to its end
law six_after:
  for b: String
  for +x: String
  for +e: {From.only(b, Chars.six()) == True{} : Bool}
  for ex: {Http.host.six(x, True{}) == True{} : Bool}
  {Http.host.six(b ++ x, True{}) == True{} : Bool}

def six_after(b, x, e, ex):
  match b:
    case SNil{}:
      ex
    case SCon{+h, +t}:
      +in = first_in(h, t, Chars.six(), e)
      %Equal.sym(Bool, Char.is_eq(h, ']'), False{},
        apart(Chars.six(), h, ']', False{}, in, {==}))
        : {Http.host.six.step(_, Url.v6.char(h),
          _u => Http.host.port(t ++ x),
          _v => Http.host.six(t ++ x, True{})) == True{} : Bool}
      %Equal.sym(Bool, Url.v6.char(h), True{}, holds_yes(Chars.six(), h, in))
        : {Http.host.six.step(False{}, _,
          _u => Http.host.port(t ++ x),
          _v => Http.host.six(t ++ x, True{})) == True{} : Bool}
      six_after(t, x, rest_in(h, t, Chars.six(), e), ex)

# the colon makes the rest an address, whatever came before it
law six_colon:
  for k: Bool
  for +r: String
  for e: {Http.host.six(r, True{}) == True{} : Bool}
  {Http.host.six(SCon{':', r}, k) == True{} : Bool}

def six_colon(k, r, e):
  match k:
    case True{}:
      e
    case False{}:
      e

def Laws.ok_six(a, b, ea, eb):
  +r = b ++ "]"
  +E = six_after(b, "]", flip(From.only(b, Chars.six()), True{}, eb), {==})
  six_past(a, SCon{':', r}, False{}, flip(From.only(a, Chars.six()), True{}, ea),
    k => six_colon(k, r, E))

def Laws.ok_six_port(a, b, port, ea, eb, ep):
  +r = b ++ "]:" ++ port
  +E = six_after(b, "]:" ++ port, flip(From.only(b, Chars.six()), True{}, eb),
    Equal.trans(Bool, Http.host.digits(port), From.only(port, Chars.digits()),
      True{}, digits_is(port),
      flip(From.only(port, Chars.digits()), True{}, ep)))
  six_past(a, SCon{':', r}, False{}, flip(From.only(a, Chars.six()), True{}, ea),
    k => six_colon(k, r, E))

# a step is false when both ways on are
law six_step:
  for end: Bool
  for ok: Bool
  for +port: Bool
  for +rest: Bool
  for ep: {port == False{} : Bool}
  for er: {rest == False{} : Bool}
  {Http.host.six.step(end, ok, _u => port, _v => rest) == False{} : Bool}

def six_step(end, ok, port, rest, ep, er):
  match end ok:
    case True{} _:
      ep
    case False{} True{}:
      er
    case False{} False{}:
      {==}

# a step that is no end is false when the way on is
law six_mid:
  for ok: Bool
  for +port: Bool
  for +rest: Bool
  for e: {rest == False{} : Bool}
  {Http.host.six.step(False{}, ok, _u => port, _v => rest) == False{} : Bool}

def six_mid(ok, port, rest, e):
  match ok:
    case True{}:
      e
    case False{}:
      {==}

# with no end in sight, it is none
law six_open:
  for t: String
  for +colon: Bool
  for +e: {Absent.avoids(t, ']') == True{} : Bool}
  {Http.host.six(t, colon) == False{} : Bool}

def six_open(t, colon, e):
  match t:
    case SNil{}:
      {==}
    case SCon{+h, +u}:
      +here = Bool.not(Char.is_eq(h, ']'))
      %Equal.sym(Bool, Char.is_eq(h, ']'), False{},
        M1.eq.not.true(Char.is_eq(h, ']'),
          M1.eq.and.left(here, Absent.avoids(u, ']'), e)))
        : {Http.host.six.step(_, Url.v6.char(h),
          _u => Bool.and(colon, Http.host.port(u)),
          _v => Http.host.six(u, Bool.or(colon, Char.is_eq(h, ':'))))
          == False{} : Bool}
      six_mid(Url.v6.char(h), Bool.and(colon, Http.host.port(u)),
        Http.host.six(u, Bool.or(colon, Char.is_eq(h, ':'))),
        six_open(u, Bool.or(colon, Char.is_eq(h, ':')),
          M1.eq.and.right(here, Absent.avoids(u, ']'), e)))

def Laws.bad_six_open(t, e):
  six_open(t, False{}, flip(Absent.avoids(t, ']'), True{}, e))

# up to its `]`, an address is none if what follows is no port
law six_rest:
  for a: String
  for +rest: String
  for +colon: Bool
  for +e: {Absent.avoids(a, ']') == True{} : Bool}
  for +er: {Http.host.port(rest) == False{} : Bool}
  {Http.host.six(a ++ SCon{']', rest}, colon) == False{} : Bool}

def six_rest(a, rest, colon, e, er):
  match a:
    case SNil{}:
      M2.and_false(colon, Http.host.port(rest), er)
    case SCon{+h, +u}:
      +here = Bool.not(Char.is_eq(h, ']'))
      +next = Bool.or(colon, Char.is_eq(h, ':'))
      +more = u ++ SCon{']', rest}
      %Equal.sym(Bool, Char.is_eq(h, ']'), False{},
        M1.eq.not.true(Char.is_eq(h, ']'),
          M1.eq.and.left(here, Absent.avoids(u, ']'), e)))
        : {Http.host.six.step(_, Url.v6.char(h),
          _u => Bool.and(colon, Http.host.port(more)),
          _v => Http.host.six(more, next)) == False{} : Bool}
      six_mid(Url.v6.char(h), Bool.and(colon, Http.host.port(more)),
        Http.host.six(more, next),
        six_rest(u, rest, next, M1.eq.and.right(here, Absent.avoids(u, ']'), e),
          er))

# two that are false
law still_none:
  for a: Bool
  for b: Bool
  for ea: {a == False{} : Bool}
  for eb: {b == False{} : Bool}
  {Bool.or(a, b) == False{} : Bool}

def still_none(a, b, ea, eb):
  match a:
    case True{}:
      ea
    case False{}:
      eb

# nor if it has had no colon by then
law six_plain:
  for a: String
  for +rest: String
  for +colon: Bool
  for +ek: {colon == False{} : Bool}
  for +e: {Absent.avoids(a, ']') == True{} : Bool}
  for +ec: {Absent.avoids(a, ':') == True{} : Bool}
  {Http.host.six(a ++ SCon{']', rest}, colon) == False{} : Bool}

def six_plain(a, rest, colon, ek, e, ec):
  match a:
    case SNil{}:
      Equal.cong(Bool, Bool, k => Bool.and(k, Http.host.port(rest)), colon,
        False{}, ek)
    case SCon{+h, +u}:
      +here = Bool.not(Char.is_eq(h, ']'))
      +none = Bool.not(Char.is_eq(h, ':'))
      +next = Bool.or(colon, Char.is_eq(h, ':'))
      +more = u ++ SCon{']', rest}
      %Equal.sym(Bool, Char.is_eq(h, ']'), False{},
        M1.eq.not.true(Char.is_eq(h, ']'),
          M1.eq.and.left(here, Absent.avoids(u, ']'), e)))
        : {Http.host.six.step(_, Url.v6.char(h),
          _u => Bool.and(colon, Http.host.port(more)),
          _v => Http.host.six(more, next)) == False{} : Bool}
      six_mid(Url.v6.char(h), Bool.and(colon, Http.host.port(more)),
        Http.host.six(more, next),
        six_plain(u, rest, next,
          still_none(colon, Char.is_eq(h, ':'), ek,
            M1.eq.not.true(Char.is_eq(h, ':'),
              M1.eq.and.left(none, Absent.avoids(u, ':'), ec))),
          M1.eq.and.right(here, Absent.avoids(u, ']'), e),
          M1.eq.and.right(none, Absent.avoids(u, ':'), ec)))

def Laws.bad_six_plain(a, rest, e, ec):
  six_plain(a, rest, False{}, {==}, flip(Absent.avoids(a, ']'), True{}, e),
    flip(Absent.avoids(a, ':'), True{}, ec))

def Laws.bad_six_rest(a, c, rest, e, ec):
  six_rest(a, SCon{c, rest}, False{}, flip(Absent.avoids(a, ']'), True{}, e),
    Equal.cong(Bool, Bool, k => Safe.all.step(k, _u => Http.host.digits(rest)),
      Char.is_eq(c, ':'), False{}, flip(Char.is_eq(c, ':'), False{}, ec)))

def Laws.bad_six_port(a, port, e, ep):
  six_rest(a, SCon{':', port}, False{}, flip(Absent.avoids(a, ']'), True{}, e),
    Equal.trans(Bool, Http.host.digits(port), From.only(port, Chars.digits()),
      False{}, digits_is(port),
      flip(From.only(port, Chars.digits()), False{}, ep)))

# --- a character that is none of a host's ---

law digits_bad:
  for a: String
  for +c: Char
  for +b: String
  for +e: {Url.holds(Chars.digits(), c) == False{} : Bool}
  {Http.host.digits(a ++ SCon{c, b}) == False{} : Bool}

def digits_bad(a, c, b, e):
  match a:
    case SNil{}:
      Equal.cong(Bool, Bool, k => Safe.all.step(k, _u => Http.host.digits(b)),
        Url.holds(Chars.digits(), c), False{}, e)
    case SCon{+h, +t}:
      M2.step_false(Url.holds(Chars.digits(), h),
        Http.host.digits(t ++ SCon{c, b}), digits_bad(t, c, b, e))

law port_bad:
  for a: String
  for +c: Char
  for +b: String
  for +ec: {Char.is_eq(c, ':') == False{} : Bool}
  for +e: {Url.holds(Chars.digits(), c) == False{} : Bool}
  {Http.host.port(a ++ SCon{c, b}) == False{} : Bool}

def port_bad(a, c, b, ec, e):
  match a:
    case SNil{}:
      Equal.cong(Bool, Bool, k => Safe.all.step(k, _u => Http.host.digits(b)),
        Char.is_eq(c, ':'), False{}, ec)
    case SCon{+h, +t}:
      M2.step_false(Char.is_eq(h, ':'), Http.host.digits(t ++ SCon{c, b}),
        digits_bad(t, c, b, e))

# a step of a name is false when every way on is
law name_step:
  for k: Http.HostChar
  for rest: Nat -> Bool
  for +port: Bool
  for er: @n: Nat -> {rest(n) == False{} : Bool}
  for ep: {port == False{} : Bool}
  {Http.host.name.step(k, rest, _u => port) == False{} : Bool}

def name_step(k, rest, port, er, ep):
  match k:
    case Http.Plain{}:
      er(0n)
    case Http.Percent{}:
      er(2n)
    case Http.Colon{}:
      ep
    case Http.Alien{}:
      {==}

law name_bad:
  for a: String
  for +c: Char
  for +b: String
  for +hex: Nat
  for +ec: {Http.host.char(c) == Http.Alien{} : Http.HostChar}
  for +ed: {Url.holds(Chars.digits(), c) == False{} : Bool}
  for +eh: {Url.holds(Chars.hex(), c) == False{} : Bool}
  {Http.host.name(a ++ SCon{c, b}, hex) == False{} : Bool}

def name_bad(a, c, b, hex, ec, ed, eh):
  match a hex:
    case SNil{} 0n:
      Equal.cong(Http.HostChar, Bool, k => Http.host.name.step(k,
        n => Http.host.name(b, n), _u => Http.host.digits(b)),
        Http.host.char(c), Http.Alien{}, ec)
    case SNil{} 1n+k:
      Equal.cong(Bool, Bool, f => Safe.all.step(f, _u => Http.host.name(b, k)),
        Url.holds(Chars.hex(), c), False{}, eh)
    case SCon{+h, +t} 0n:
      name_step(Http.host.char(h), n => Http.host.name(t ++ SCon{c, b}, n),
        Http.host.digits(t ++ SCon{c, b}),
        n => name_bad(t, c, b, n, ec, ed, eh), digits_bad(t, c, b, ed))
    case SCon{+h, +t} 1n+k:
      M2.step_false(Url.holds(Chars.hex(), h),
        Http.host.name(t ++ SCon{c, b}, k), name_bad(t, c, b, k, ec, ed, eh))

law six_bad:
  for a: String
  for +c: Char
  for +b: String
  for +colon: Bool
  for +ee: {Char.is_eq(c, ']') == False{} : Bool}
  for +ev: {Url.v6.char(c) == False{} : Bool}
  for +ec: {Char.is_eq(c, ':') == False{} : Bool}
  for +ed: {Url.holds(Chars.digits(), c) == False{} : Bool}
  {Http.host.six(a ++ SCon{c, b}, colon) == False{} : Bool}

def six_bad(a, c, b, colon, ee, ev, ec, ed):
  match a:
    case SNil{}:
      %Equal.sym(Bool, Char.is_eq(c, ']'), False{}, ee)
        : {Http.host.six.step(_, Url.v6.char(c),
          _u => Bool.and(colon, Http.host.port(b)),
          _v => Http.host.six(b, Bool.or(colon, Char.is_eq(c, ':'))))
          == False{} : Bool}
      Equal.cong(Bool, Bool, k => Http.host.six.step(False{}, k,
        _u => Bool.and(colon, Http.host.port(b)),
        _v => Http.host.six(b, Bool.or(colon, Char.is_eq(c, ':')))),
        Url.v6.char(c), False{}, ev)
    case SCon{+h, +t}:
      +next = Bool.or(colon, Char.is_eq(h, ':'))
      +port = Http.host.port(t ++ SCon{c, b})
      six_step(Char.is_eq(h, ']'), Url.v6.char(h), Bool.and(colon, port),
        Http.host.six(t ++ SCon{c, b}, next),
        M2.and_false(colon, port, port_bad(t, c, b, ec, ed)),
        six_bad(t, c, b, next, ee, ev, ec, ed))

# either way a value is read
law ok_step:
  for six: Bool
  for +h: Char
  for +t: String
  for e1: {Http.host.six(t, False{}) == False{} : Bool}
  for e2: {Http.host.name(SCon{h, t}, 0n) == False{} : Bool}
  {Http.host.ok.at(six, h, t) == False{} : Bool}

def ok_step(six, h, t, e1, e2):
  match six:
    case True{}:
      e1
    case False{}:
      e2

law char_bad:
  for a: String
  for +c: Char
  for +b: String
  for +e: {Absent.avoids(Chars.any(), c) == True{} : Bool}
  for +ec: {Http.host.char(c) == Http.Alien{} : Http.HostChar}
  for +ed: {Url.holds(Chars.digits(), c) == False{} : Bool}
  for +eh: {Url.holds(Chars.hex(), c) == False{} : Bool}
  {Http.host.ok(a ++ SCon{c, b}) == False{} : Bool}

def char_bad(a, c, b, e, ec, ed, eh):
  match a:
    case SNil{}:
      Equal.trans(Bool, Http.host.ok(SCon{c, b}),
        Http.host.name(SCon{c, b}, 0n), False{},
        Equal.cong(Bool, Bool, k => Http.host.ok.at(k, c, b),
          Char.is_eq(c, '['), False{},
          apart(Chars.any(), c, '[', True{}, e, {==})),
        name_bad("", c, b, 0n, ec, ed, eh))
    case SCon{+h, +t}:
      ok_step(Char.is_eq(h, '['), h, t ++ SCon{c, b},
        six_bad(t, c, b, False{}, apart(Chars.any(), c, ']', True{}, e, {==}),
          holds_no(Chars.six(), c, sub(Chars.six(), Chars.any(), c, {==}, e)),
          apart(Chars.any(), c, ':', True{}, e, {==}), ed),
        name_bad(SCon{h, t}, c, b, 0n, ec, ed, eh))

def Laws.bad_char(a, c, b, e):
  +E = flip(Absent.avoids(Chars.any(), c), True{}, e)
  char_bad(a, c, b, E, char_alien(c, E),
    holds_no(Chars.digits(), c, sub(Chars.digits(), Chars.any(), c, {==}, E)),
    holds_no(Chars.hex(), c, sub(Chars.hex(), Chars.any(), c, {==}, E)))

law bracket_bad:
  for +a: String
  for +c: Char
  for +b: String
  for +hex: Nat
  for +d: Char
  for ec: {Http.host.char(d) == Http.Alien{} : Http.HostChar}
  for ed: {Url.holds(Chars.digits(), d) == False{} : Bool}
  for eh: {Url.holds(Chars.hex(), d) == False{} : Bool}
  for e: {Char.is_eq(c, d) == True{} : Bool}
  {Http.host.name(a ++ SCon{c, b}, hex) == False{} : Bool}

def bracket_bad(a, c, b, hex, d, ec, ed, eh, e):
  Equal.trans(Bool, Http.host.name(a ++ SCon{c, b}, hex),
    Http.host.name(a ++ SCon{d, b}, hex), False{},
    Equal.cong(Char, Bool, x => Http.host.name(a ++ SCon{x, b}, hex), c, d,
      One.char_eq_true(c, d, e)),
    name_bad(a, d, b, hex, ec, ed, eh))

law either_bad:
  for +a: String
  for +c: Char
  for +b: String
  for +hex: Nat
  for open: Bool
  for eo: {Char.is_eq(c, '[') == open : Bool}
  for e: {True{} == Bool.or(open, Char.is_eq(c, ']')) : Bool}
  {Http.host.name(a ++ SCon{c, b}, hex) == False{} : Bool}

def either_bad(a, c, b, hex, open, eo, e):
  match open:
    case True{}:
      bracket_bad(a, c, b, hex, '[', {==}, {==}, {==}, eo)
    case False{}:
      bracket_bad(a, c, b, hex, ']', {==}, {==}, {==},
        Equal.sym(Bool, True{}, Char.is_eq(c, ']'), e))

def Laws.bad_name_char(a, c, b, hex, e):
  either_bad(a, c, b, hex, Char.is_eq(c, '['), {==}, e)
