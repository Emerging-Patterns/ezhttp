# proofs of laws/RequestBodyNeverGuessed.bend
import Base
import ../src/http.bend as Http
import ../laws/RequestBodyNeverGuessed.bend as Laws
import ../laws/defs/CharacterAbsent.bend as D1
import ../laws/defs/HeadRefused.bend as R
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/EqualMeansOne.bend as One
import ./lemmas/HeadRefusals.bend as Ref
import ./lemmas/TrimmedBlanks.bend as Trim
import ./SplitAtCharacter.bend as PSplit
import ../laws/SplitAtCharacter.bend as Split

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
      _v => Http.head.fault.more(String.split(start, ' '), Http.version.of(start), ls)))
    == Some{"a header name has whitespace before its colon"}
    : Maybe<&2, String>}
  {==}

# nothing after a number changes it
law add_zero:
  for +n: Nat
  {Nat.add(n, 0n) == n : Nat}

def add_zero(n):
  match n:
    case 0n:
      {==}
    case 1n+m:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(m, 0n), m, add_zero(m))

# three numbers add up the same either way
law add_assoc:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}

def add_assoc(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+m:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(m, Nat.add(b, c)),
        Nat.add(Nat.add(m, b), c), add_assoc(m, b, c))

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
  +te = Http.head.fault.more(String.split(start, ' '), Http.version.of(start), ls)
  Ref.refused_or(Http.fault.when(Http.head.spaced(ls),
    "a header name has whitespace before its colon"),
    Http.fault.or(hosts, _v => te), Ref.refused_or(hosts, te,
      Ref.refused_here(Http.coding.fault(String.eq(Http.version.of(start),
        "HTTP/1.0"), ls), Http.fault.or(Http.fault.when(
          Bool.not(Http.line.ok(start)),
          "the request line is not a method, a target and an HTTP/1 version"),
          _v => Http.fault.when(Nat.is_lt(1n, Http.coding.count(
            Http.head.values(ls, "transfer-encoding"))),
            "Transfer-Encoding has a coding beside chunked")),
        old_coded(start, ls, v, more, ev, et))))

# --- a coding beside chunked ---

def Laws.fault_coded_twice(start, ls, e):
  +v = Http.version.of(start)
  +hosts = Http.host.fault(v, Http.head.values(ls, "host"))
  +many = {Nat.is_lt(1n, Http.coding.count(Http.head.values(ls,
    "transfer-encoding"))) : Bool}
  +last = Http.fault.when(many, "Transfer-Encoding has a coding beside chunked")
  +line = Http.fault.when(Bool.not(Http.line.ok(start)),
    "the request line is not a method, a target and an HTTP/1 version")
  Ref.refused_or(Http.fault.when(Http.head.spaced(ls),
    "a header name has whitespace before its colon"),
    Http.fault.or(hosts, _v => Http.head.fault.more(String.split(start, ' '), v, ls)),
    Ref.refused_or(hosts, Http.head.fault.more(String.split(start, ' '), v, ls),
      Ref.refused_or(Http.coding.fault(String.eq(v, "HTTP/1.0"), ls),
        Http.fault.or(line, _v => last), Ref.refused_or(line, last,
          Equal.cong(Bool, Bool, b => R.refused(Http.fault.when(b,
            "Transfer-Encoding has a coding beside chunked")), many, True{},
            e)))))

# the codings of two lists put together
law items_append:
  for +xs: List<&2, String>
  for +ys: List<&2, String>
  {Http.coding.items(List.append(&2, String, xs, ys))
    == Nat.add(Http.coding.items(xs), Http.coding.items(ys)) : Nat}

def items_append(xs, ys):
  match xs:
    case []:
      {==}
    case +h <> +t:
      +one = {Bool.pick(Nat, String.is_empty(Http.blanks.trim(h)), 0n, 1n)
        : Nat}
      Equal.trans(Nat, Nat.add(one, Http.coding.items(List.append(&2, String, t,
        ys))), Nat.add(one, Nat.add(Http.coding.items(t),
          Http.coding.items(ys))), Nat.add(Nat.add(one, Http.coding.items(t)),
          Http.coding.items(ys)),
        Equal.cong(Nat, Nat, n => Nat.add(one, n),
          Http.coding.items(List.append(&2, String, t, ys)),
          Nat.add(Http.coding.items(t), Http.coding.items(ys)),
          items_append(t, ys)),
        add_assoc(one, Http.coding.items(t), Http.coding.items(ys)))

def Laws.count_fields(vs, ws):
  match vs:
    case []:
      {==}
    case +v <> +t:
      +one = {Http.coding.items(String.split(v, ',')) : Nat}
      Equal.trans(Nat, Nat.add(one, Http.coding.count(List.append(&2, String, t,
        ws))), Nat.add(one, Nat.add(Http.coding.count(t),
          Http.coding.count(ws))), Nat.add(Nat.add(one, Http.coding.count(t)),
          Http.coding.count(ws)),
        Equal.cong(Nat, Nat, n => Nat.add(one, n),
          Http.coding.count(List.append(&2, String, t, ws)),
          Nat.add(Http.coding.count(t), Http.coding.count(ws)),
          Laws.count_fields(t, ws)),
        add_assoc(one, Http.coding.count(t), Http.coding.count(ws)))

def Laws.count_comma(a, b):
  +xs = {String.split(a, ',') : List<&2, String>}
  +ys = {String.split(b, ',') : List<&2, String>}
  %Equal.sym(List<&2, String>, String.split(a ++ SCon{',', b}, ','),
    List.append(&2, String, xs, ys), Trim.split_join(a, ',', b)) :
    {Nat.add(Http.coding.items(_), 0n) == Nat.add(Nat.add(Http.coding.items(xs),
      0n), Nat.add(Http.coding.items(ys), 0n)) : Nat}
  %Equal.sym(Nat, Nat.add(Http.coding.items(xs), 0n), Http.coding.items(xs),
    add_zero(Http.coding.items(xs))) :
    {Nat.add(Http.coding.items(List.append(&2, String, xs, ys)), 0n)
      == Nat.add(_, Nat.add(Http.coding.items(ys), 0n)) : Nat}
  %Equal.sym(Nat, Nat.add(Http.coding.items(ys), 0n), Http.coding.items(ys),
    add_zero(Http.coding.items(ys))) :
    {Nat.add(Http.coding.items(List.append(&2, String, xs, ys)), 0n)
      == Nat.add(Http.coding.items(xs), _) : Nat}
  Equal.trans(Nat, Nat.add(Http.coding.items(List.append(&2, String, xs, ys)),
    0n), Http.coding.items(List.append(&2, String, xs, ys)),
    Nat.add(Http.coding.items(xs), Http.coding.items(ys)),
    add_zero(Http.coding.items(List.append(&2, String, xs, ys))),
    items_append(xs, ys))

def Laws.count_one(a, e):
  +one = {Bool.pick(Nat, String.is_empty(Http.blanks.trim(a)), 0n, 1n) : Nat}
  %Equal.sym(List<&2, String>, String.split(a, ','), [a], Split.split_whole(a,
    ',', Equal.sym(Bool, True{}, D1.avoids(a, ','), e))) :
    {Nat.add(Http.coding.items(_), 0n) == one : Nat}
  Equal.trans(Nat, Nat.add(Nat.add(one, 0n), 0n), Nat.add(one, 0n), one,
    add_zero(Nat.add(one, 0n)), add_zero(one))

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
