# proofs of laws/UrlIpv6Host.bend
import Base
import ../src/safe.bend as Safe
import ../src/url.bend as Url
import ../laws/defs/CharacterAbsent.bend as Absent
import ../laws/defs/CharactersFrom.bend as From
import ../laws/UrlIpv6Host.bend as Laws
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/EqualMeansOne.bend as One
import ./lemmas/SafeText.bend as Text

# the characters an address may hold
def set() -> String:
  "0123456789abcdefABCDEF:."

# --- what text may be an address ---

# holding a character here or later is not avoiding it here and later
def or_not(
  b: Bool,
  x: Bool,
  y: Bool,
  e: {x == Bool.not(y) : Bool}
) -> {Bool.or(b, x) == Bool.not(Bool.and(Bool.not(b), y)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

# holding a character is not avoiding it
def holds_is(
  s: String,
  +c: Char
) -> {Url.holds(s, c) == Bool.not(Absent.avoids(s, c)) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      or_not(Char.is_eq(h, c), Url.holds(t, c), Absent.avoids(t, c),
        holds_is(t, c))

# a step is a conjunction
def step_and(
  b: Bool,
  x: Bool
) -> {Safe.all.step(b, _u => x) == Bool.and(b, x) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the characters checked are the set's
def chars_is(s: String) -> {Url.v6.chars(s) == From.only(s, set()) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      %Equal.sym(Bool, Url.v6.char(c), Bool.not(Absent.avoids(set(), c)),
        holds_is(set(), c))
        : {Safe.all.step(_, _u => Url.v6.chars(t))
          == Bool.and(Bool.not(Absent.avoids(set(), c)), From.only(t, set()))
          : Bool}
      %Equal.sym(Bool, Url.v6.chars(t), From.only(t, set()), chars_is(t))
        : {Safe.all.step(Bool.not(Absent.avoids(set(), c)), _u => _)
          == Bool.and(Bool.not(Absent.avoids(set(), c)), From.only(t, set()))
          : Bool}
      step_and(Bool.not(Absent.avoids(set(), c)), From.only(t, set()))

# --- where the brackets end ---

# a character that may stand in an address is not the `]`
def not_end(
  b: Bool,
  +c: Char,
  q: {Char.is_eq(c, ']') == b : Bool},
  e: {Url.v6.char(c) == True{} : Bool}
) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, False{}, Url.v6.char(c), True{},
        Equal.cong(Char, Bool, x => Url.v6.char(x), ']', c,
          Equal.sym(Char, c, ']', One.char_eq_true(c, ']', q))), e)

# an address holds no `]`
def no_bracket(
  s: String,
  +e: {Url.v6.chars(s) == True{} : Bool}
) -> {Absent.avoids(s, ']') == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      %Equal.sym(Bool, Bool.not(Char.is_eq(c, ']')), True{},
        not_end(Char.is_eq(c, ']'), c, {==},
          Text.step_left(Url.v6.char(c), Url.v6.chars(t), e)))
        : {Bool.and(_, Absent.avoids(t, ']')) == True{} : Bool}
      no_bracket(t, Text.step_right(Url.v6.char(c), Url.v6.chars(t), e))

# text with no `]` in it starts with none
def first(
  +c: Char,
  +t: String,
  e: {Absent.avoids(SCon{c, t}, ']') == True{} : Bool}
) -> {Char.is_eq(c, ']') == False{} : Bool}:
  M1.eq.not.true(Char.is_eq(c, ']'),
    M1.eq.and.left(Bool.not(Char.is_eq(c, ']')), Absent.avoids(t, ']'), e))

# and has none after it
def later(
  +c: Char,
  +t: String,
  e: {Absent.avoids(SCon{c, t}, ']') == True{} : Bool}
) -> {Absent.avoids(t, ']') == True{} : Bool}:
  M1.eq.and.right(Bool.not(Char.is_eq(c, ']')), Absent.avoids(t, ']'), e)

# text with no `]` in it is cut whole at the one after it
def cut_ends(
  s: String,
  +rest: String,
  +e: {Absent.avoids(s, ']') == True{} : Bool}
) -> {Url.v6.cut(s ++ "]" ++ rest) == Url.Cut{s, rest} : Url.Cut}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      %Equal.sym(Bool, Char.is_eq(c, ']'), False{}, first(c, t, e))
        : {Url.v6.cut.on(_, c, t ++ "]" ++ rest,
            _u => Url.v6.cut(t ++ "]" ++ rest))
          == Url.Cut{SCon{c, t}, rest} : Url.Cut}
      %Equal.sym(Url.Cut, Url.v6.cut(t ++ "]" ++ rest), Url.Cut{t, rest},
        cut_ends(t, rest, later(c, t, e)))
        : {Url.v6.cut.keep(c, _) == Url.Cut{SCon{c, t}, rest} : Url.Cut}
      {==}

# text with no `]` in it is not cut
def no_end(
  s: String,
  +e: {Absent.avoids(s, ']') == True{} : Bool}
) -> {Url.v6.cut(s) == Url.NoEnd{} : Url.Cut}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      %Equal.sym(Bool, Char.is_eq(c, ']'), False{}, first(c, t, e))
        : {Url.v6.cut.on(_, c, t, _u => Url.v6.cut(t)) == Url.NoEnd{}
          : Url.Cut}
      %Equal.sym(Url.Cut, Url.v6.cut(t), Url.NoEnd{},
        no_end(t, later(c, t, e)))
        : {Url.v6.cut.keep(c, _) == Url.NoEnd{} : Url.Cut}
      {==}

# an address is cut whole at the `]` after it
def address_ends(
  +s: String,
  +rest: String,
  e: {Url.v6.text(s) == True{} : Bool}
) -> {Url.v6.cut(s ++ "]" ++ rest) == Url.Cut{s, rest} : Url.Cut}:
  cut_ends(s, rest, no_bracket(s,
    M1.eq.and.left(Url.v6.chars(s), Url.holds(s, ':'), e)))

# --- the laws ---

def Laws.url_host(_scheme, _ps, _query):
  {==}

def Laws.v6_text(s):
  %Equal.sym(Bool, Url.v6.chars(s), From.only(s, set()), chars_is(s))
    : {Bool.and(_, Url.holds(s, ':'))
      == Bool.and(From.only(s, set()), Bool.not(Absent.avoids(s, ':'))) : Bool}
  %Equal.sym(Bool, Url.holds(s, ':'), Bool.not(Absent.avoids(s, ':')),
    holds_is(s, ':'))
    : {Bool.and(From.only(s, set()), _)
      == Bool.and(From.only(s, set()), Bool.not(Absent.avoids(s, ':'))) : Bool}
  {==}

def Laws.v6_host(scheme, s, rest, path, e):
  %Equal.sym(Url.Cut, Url.v6.cut(s ++ "]" ++ rest), Url.Cut{s, rest},
    address_ends(s, rest, e))
    : {Url.parse.v6(_, scheme, path)
      == Url.parse.port(Url.v6.port(rest, scheme), scheme, "[" ++ s ++ "]", path)
      : Url.Loc}
  %Equal.sym(Bool, Url.v6.text(s), True{}, e)
    : {Url.parse.v6.on(_, scheme, s, rest, path)
      == Url.parse.port(Url.v6.port(rest, scheme), scheme, "[" ++ s ++ "]", path)
      : Url.Loc}
  {==}

def Laws.v6_port_absent(_scheme):
  {==}

def Laws.v6_port_alike(_host, _port, _scheme):
  {==}

def Laws.v6_port_junk(c, t, scheme, e):
  %Equal.sym(Bool, Char.is_eq(c, ':'), False{}, e)
    : {Url.v6.port.on(_, t, scheme) == None{} : Maybe<&2, U32>}
  {==}

def Laws.v6_refused(scheme, s, rest, path, c, e):
  %Equal.sym(Url.Cut, Url.v6.cut(s ++ "]" ++ rest), Url.Cut{s, rest}, cut_ends(s, rest, c))
    : {Url.parse.v6(_, scheme, path) == Url.Bad{Url.v6.bad()} : Url.Loc}
  %Equal.sym(Bool, Url.v6.text(s), False{}, e)
    : {Url.parse.v6.on(_, scheme, s, rest, path) == Url.Bad{Url.v6.bad()}
      : Url.Loc}
  {==}

def Laws.v6_unclosed(scheme, s, path, e):
  %Equal.sym(Url.Cut, Url.v6.cut(s), Url.NoEnd{}, no_end(s, e))
    : {Url.parse.v6(_, scheme, path) == Url.Bad{Url.v6.bad()} : Url.Loc}
  {==}

def Laws.other_host(scheme, hostport, path, e):
  %Equal.sym(Bool, Url.bracketed(hostport), False{}, e)
    : {Url.parse.host.on(_, scheme, hostport, path)
      == Url.parse.auth(scheme, String.split(hostport, ':'), path) : Url.Loc}
  {==}

def Laws.dial_v6(s, e):
  %Equal.sym(Url.Cut, Url.v6.cut(s ++ "]"), Url.Cut{s, ""},
    address_ends(s, "", e))
    : {Url.dial.of(_, "[" ++ s ++ "]") == s : String}
  {==}

def Laws.dial_other(host, e):
  %Equal.sym(Bool, Url.bracketed(host), False{}, e)
    : {Url.dial.on(_, host) == host : String}
  {==}
