# proofs of laws/RequestBodyNeverGuessed.bend
import Base
import ../src/http.bend as Http
import ../laws/RequestBodyNeverGuessed.bend as Laws
import ../laws/defs/CharacterAbsent.bend as D1
import ../laws/defs/HeadRefused.bend as R
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/EqualMeansOne.bend as One
import ./lemmas/HeadRefusals.bend as Ref

def Laws.ask_unframed(_method, _target, _hs, _body):
  {==}

def Laws.ask_unread(method, target, hs, lens, body, ea, er):
  %ea : {Http.ask.agree(method, target, hs, Http.NoCoding{}, lens, body, _)
    == Http.Bad{Http.clen.bad()} : Http.Request}
  %er : {Http.ask.len(method, target, hs, _, body)
    == Http.Bad{Http.clen.bad()} : Http.Request}
  {==}

def Laws.ask_coded(method, target, hs, lens, body, ea):
  %ea : {Http.ask.agree(method, target, hs, Http.OtherCoding{}, lens, body, _)
    == Http.Bad{"Transfer-Encoding is not chunked"} : Http.Request}
  {==}

# --- whitespace before a colon ---

def Laws.fault_spaced(start, ls, e):
  %e : {Http.fault.or(Http.fault.when(_,
    "a header name has whitespace before its colon"),
    _u => Http.fault.or(Http.host.fault(Http.version.of(start),
      Http.head.values(ls, "host")),
      _v => Http.coding.fault(String.eq(Http.version.of(start), "HTTP/1.0"),
        ls)))
    == Some{"a header name has whitespace before its colon"}
    : Maybe<&2, String>}
  {==}

# a coding there is, chunked or not
law coded:
  for chunked: Bool
  {Http.coding.any(Http.coding.of(chunked)) == True{} : Bool}

def coded(chunked):
  match chunked:
    case True{}:
      {==}
    case False{}:
      {==}

law old_coded:
  for +start: String
  for +ls: List<&2, String>
  for +v: String
  for +more: List<&2, String>
  for ev: {"HTTP/1.0" == Http.version.of(start) : String}
  for et: {v <> more == Http.head.values(ls, "transfer-encoding")
    : List<&2, String>}
  {R.refused(Http.coding.fault(String.eq(Http.version.of(start), "HTTP/1.0"),
    ls)) == True{} : Bool}

def old_coded(_start, _ls, v, more, ev, et):
  %ev : {R.refused(Http.coding.fault(String.eq(_, "HTTP/1.0"), _ls)) == True{}
    : Bool}
  %et : {R.refused(Http.fault.when(Http.coding.any(Http.coding.read(_)),
    "an HTTP/1.0 request has a Transfer-Encoding")) == True{} : Bool}
  Equal.cong(Bool, Bool, b => R.refused(Http.fault.when(b,
    "an HTTP/1.0 request has a Transfer-Encoding")),
    Http.coding.any(Http.coding.of(String.eq(Http.coding.final(v <> more, ""),
      "chunked"))), True{},
    coded(String.eq(Http.coding.final(v <> more, ""), "chunked")))

def Laws.fault_coded_old(start, ls, v, more, ev, et):
  +hosts = Http.host.fault(Http.version.of(start), Http.head.values(ls, "host"))
  +te = Http.coding.fault(String.eq(Http.version.of(start), "HTTP/1.0"), ls)
  Ref.refused_or(Http.fault.when(Http.head.spaced(ls),
    "a header name has whitespace before its colon"),
    Http.fault.or(hosts, _v => te), Ref.refused_or(hosts, te,
      old_coded(start, ls, v, more, ev, et)))

# past a name's character that is no colon, the walk goes on
law walk_on:
  for +h: Char
  for +rest: Bool
  for sp: Bool
  for en: {Bool.not(Char.is_eq(h, ':')) == True{} : Bool}
  {Http.name.spaced.step(Char.is_eq(h, ':'), sp, _u => rest) == rest : Bool}

def walk_on(h, rest, sp, en):
  +s2 = sp
  Equal.cong(Bool, Bool, b => Http.name.spaced.step(b, s2, _u => rest),
    Char.is_eq(h, ':'), False{}, M1.eq.not.true(Char.is_eq(h, ':'), en))

# after a name with no colon, the line's verdict is what its last character is
law line_ends:
  for name: String
  for +c: Char
  for +value: String
  for +sp: Bool
  for +en: {True{} == D1.avoids(name, ':') : Bool}
  for +ek: {Char.is_eq(c, ':') == False{} : Bool}
  {Http.name.spaced(name ++ SCon{c, SCon{':', value}}, sp) == Http.blank(c)
    : Bool}

def line_ends(name, c, value, sp, en, ek):
  match name:
    case SNil{}:
      Equal.cong(Bool, Bool,
        b => Http.name.spaced.step(b, sp, _u => Http.blank(c)),
        Char.is_eq(c, ':'), False{}, ek)
    case SCon{+h, +t}:
      +here = Bool.not(Char.is_eq(h, ':'))
      +all = Equal.sym(Bool, True{}, Bool.and(here, D1.avoids(t, ':')), en)
      +rest = Http.name.spaced(t ++ SCon{c, SCon{':', value}}, Http.blank(h))
      Equal.trans(Bool,
        Http.name.spaced.step(Char.is_eq(h, ':'), sp, _u => rest), rest,
        Http.blank(c),
        walk_on(h, rest, sp, M1.eq.and.left(here, D1.avoids(t, ':'), all)),
        line_ends(t, c, value, Http.blank(h),
          Equal.sym(Bool, D1.avoids(t, ':'), True{},
            M1.eq.and.right(here, D1.avoids(t, ':'), all)), ek))

def Laws.spaced_only(name, c, value, sp, en, ek, ec):
  Equal.trans(Bool, Http.name.spaced(name ++ SCon{c, SCon{':', value}}, sp),
    Http.blank(c), False{},
    line_ends(name, c, value, sp, en,
      Equal.sym(Bool, False{}, Char.is_eq(c, ':'), ek)),
    Equal.sym(Bool, False{}, Http.blank(c), ec))

# a blank is no colon
law blank_ends:
  for +c: Char
  for k: Bool
  for ek: {k == Char.is_eq(c, ':') : Bool}
  for +ec: {True{} == Http.blank(c) : Bool}
  {k == False{} : Bool}

def blank_ends(c, k, ek, ec):
  match k:
    case False{}:
      {==}
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.trans(Bool, False{}, Http.blank(c), True{},
          Equal.cong(Char, Bool, x => Http.blank(x), ':', c,
            Equal.sym(Char, c, ':', One.char_eq_true(c, ':',
              Equal.sym(Bool, True{}, Char.is_eq(c, ':'), ek)))),
          Equal.sym(Bool, True{}, Http.blank(c), ec)))

law or_true:
  for a: Bool
  {Bool.or(a, True{}) == True{} : Bool}

def or_true(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.spaced_found(before, name, c, value, after, en, ec):
  match before:
    case []:
      +line = name ++ SCon{c, SCon{':', value}}
      Equal.cong(Bool, Bool, b => Bool.or(b, Http.head.spaced(after)),
        Http.name.spaced(line, False{}), True{},
        Equal.trans(Bool, Http.name.spaced(line, False{}), Http.blank(c),
          True{},
          line_ends(name, c, value, False{}, en,
            blank_ends(c, Char.is_eq(c, ':'), {==}, ec)),
          Equal.sym(Bool, True{}, Http.blank(c), ec)))
    case +h <> +t:
      +rest = Http.head.spaced(List.append(&2, String, t,
        (name ++ SCon{c, SCon{':', value}}) <> after))
      Equal.trans(Bool, Bool.or(Http.name.spaced(h, False{}), rest),
        Bool.or(Http.name.spaced(h, False{}), True{}), True{},
        Equal.cong(Bool, Bool, b => Bool.or(Http.name.spaced(h, False{}), b),
          rest, True{},
          Laws.spaced_found(t, name, c, value, after, en, ec)),
        or_true(Http.name.spaced(h, False{})))
