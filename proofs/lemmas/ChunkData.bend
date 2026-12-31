# the machine over a chunk's data, and over what follows it
import Base
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_m:
      False{}

# a text of no length is empty
law nil.of:
  for t: String
  for e: {String.length(t) == 0n : Nat}
  {t == "" : String}

def nil.of(t, e):
  match t:
    case SNil{}:
      {==}
    case SCon{h, rest}:
      M1.eq.bit.absurd(&2, {SCon{h, rest} == "" : String},
        Equal.cong(Nat, Bool, v => zero(v), 1n+String.length(rest), 0n, e))

law below:
  for n: Nat
  {Nat.is_lt(n, 0n) == False{} : Bool}

def below(n):
  match n:
    case 0n:
      {==}
    case 1n+_m:
      {==}

law nil.if:
  for +w: String
  for lf: Bool
  for e: {String.starts_with.go.if("", w, lf) == False{} : Bool}
  {lf == False{} : Bool}

def nil.if(w, lf, e):
  match lf:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, String.starts_with.go("", w), False{},
        Equal.sym(Bool, String.starts_with.go("", w), True{},
          M1.eq.starts_nil(w)), e)

# the data of a chunk, all of it: the CR is waited for, all is kept, nothing
# is marked and every octet is walked
law full.text:
  for x: String
  for +m: Nat
  for +e: {String.length(x) == 1n+m : Nat}
  {Line.scan.text(x, Line.Octets{1n+m}) == Line.DataCr{} : Line.Scan}

def full.text(x, m, e):
  match x m:
    case SNil{} _:
      M1.eq.bit.absurd(&2, {Line.Octets{1n+m} == Line.DataCr{} : Line.Scan},
        Equal.sym(Bool, True{}, False{},
          Equal.cong(Nat, Bool, v => zero(v), 0n, 1n+m, e)))
    case SCon{_c, t} 0n:
      %Equal.sym(String, t, "", nil.of(t, Equal.cong(Nat, Nat, v => pred(v),
        1n+String.length(t), 1n, e)))
        : {Line.scan.text(_, Line.DataCr{}) == Line.DataCr{} : Line.Scan}
      {==}
    case SCon{_c, t} 1n+k:
      full.text(t, k, Equal.cong(Nat, Nat, v => pred(v), 1n+String.length(t),
        2n+k, e))

law full.data:
  for x: String
  for +m: Nat
  for +e: {String.length(x) == 1n+m : Nat}
  {Line.scan.data(x, Line.Octets{1n+m}) == x : String}

def full.data(x, m, e):
  match x m:
    case SNil{} _:
      M1.eq.bit.absurd(&2, {"" == "" : String},
        Equal.sym(Bool, True{}, False{},
          Equal.cong(Nat, Bool, v => zero(v), 0n, 1n+m, e)))
    case SCon{c, t} 0n:
      %Equal.sym(String, t, "", nil.of(t, Equal.cong(Nat, Nat, v => pred(v),
        1n+String.length(t), 1n, e)))
        : {SCon{c, Line.scan.data(_, Line.DataCr{})} == SCon{c, _} : String}
      {==}
    case SCon{c, t} 1n+k:
      Equal.cong(String, String, v => SCon{c, v},
        Line.scan.data(t, Line.Octets{1n+k}), t,
        full.data(t, k, Equal.cong(Nat, Nat, v => pred(v),
          1n+String.length(t), 2n+k, e)))

law full.unmarked:
  for x: String
  for +m: Nat
  for +e: {String.length(x) == 1n+m : Nat}
  {Line.scan.unmarked(x, Line.Octets{1n+m}) == True{} : Bool}

def full.unmarked(x, m, e):
  match x m:
    case SNil{} _:
      {==}
    case SCon{_c, t} 0n:
      %Equal.sym(String, t, "", nil.of(t, Equal.cong(Nat, Nat, v => pred(v),
        1n+String.length(t), 1n, e)))
        : {Line.scan.unmarked(_, Line.DataCr{}) == True{} : Bool}
      {==}
    case SCon{_c, t} 1n+k:
      full.unmarked(t, k, Equal.cong(Nat, Nat, v => pred(v),
        1n+String.length(t), 2n+k, e))

law full.walked:
  for x: String
  for +u: String
  for +m: Nat
  for +e: {String.length(x) == 1n+m : Nat}
  {Line.scan.walked(x ++ u, Line.Octets{1n+m})
    == Nat.add(1n+m, Line.scan.walked(u, Line.DataCr{})) : Nat}

def full.walked(x, u, m, e):
  match x m:
    case SNil{} _:
      M1.eq.bit.absurd(&2, {Line.scan.walked(u, Line.Octets{1n+m})
        == Nat.add(1n+m, Line.scan.walked(u, Line.DataCr{})) : Nat},
        Equal.sym(Bool, True{}, False{},
          Equal.cong(Nat, Bool, v => zero(v), 0n, 1n+m, e)))
    case SCon{_c, t} 0n:
      %Equal.sym(String, t, "", nil.of(t, Equal.cong(Nat, Nat, v => pred(v),
        1n+String.length(t), 1n, e)))
        : {1n+Line.scan.walked(_ ++ u, Line.DataCr{})
          == 1n+Line.scan.walked(u, Line.DataCr{}) : Nat}
      {==}
    case SCon{_c, t} 1n+k:
      Equal.cong(Nat, Nat, v => 1n+v,
        Line.scan.walked(t ++ u, Line.Octets{1n+k}),
        Nat.add(1n+k, Line.scan.walked(u, Line.DataCr{})),
        full.walked(t, u, k, Equal.cong(Nat, Nat, v => pred(v),
          1n+String.length(t), 2n+k, e)))

# --- part of a chunk's data ---

law part.text:
  for x: String
  for +m: Nat
  for e: {Nat.is_lt(String.length(x), 1n+m) == True{} : Bool}
  {Line.scan.text(x, Line.Octets{1n+m})
    == Line.Octets{Nat.sub(1n+m, String.length(x))} : Line.Scan}

def part.text(x, m, e):
  match x m:
    case SNil{} _:
      {==}
    case SCon{_c, t} 0n:
      M1.eq.bit.absurd(&2, {Line.scan.text(t, Line.DataCr{})
        == Line.Octets{Nat.sub(1n, 1n+String.length(t))} : Line.Scan},
        Equal.trans(Bool, False{}, Nat.is_lt(String.length(t), 0n), True{},
          Equal.sym(Bool, Nat.is_lt(String.length(t), 0n), False{},
            below(String.length(t))), e))
    case SCon{_c, t} 1n+k:
      part.text(t, k, e)

law part.data:
  for x: String
  for +m: Nat
  for e: {Nat.is_lt(String.length(x), 1n+m) == True{} : Bool}
  {Line.scan.data(x, Line.Octets{1n+m}) == x : String}

def part.data(x, m, e):
  match x m:
    case SNil{} _:
      {==}
    case SCon{c, t} 0n:
      M1.eq.bit.absurd(&2, {SCon{c, Line.scan.data(t, Line.DataCr{})}
        == SCon{c, t} : String},
        Equal.trans(Bool, False{}, Nat.is_lt(String.length(t), 0n), True{},
          Equal.sym(Bool, Nat.is_lt(String.length(t), 0n), False{},
            below(String.length(t))), e))
    case SCon{c, t} 1n+k:
      Equal.cong(String, String, v => SCon{c, v},
        Line.scan.data(t, Line.Octets{1n+k}), t, part.data(t, k, e))

law part.unmarked:
  for x: String
  for +m: Nat
  for e: {Nat.is_lt(String.length(x), 1n+m) == True{} : Bool}
  {Line.scan.unmarked(x, Line.Octets{1n+m}) == True{} : Bool}

def part.unmarked(x, m, e):
  match x m:
    case SNil{} _:
      {==}
    case SCon{_c, t} 0n:
      M1.eq.bit.absurd(&2, {Line.scan.unmarked(t, Line.DataCr{}) == True{}
        : Bool},
        Equal.trans(Bool, False{}, Nat.is_lt(String.length(t), 0n), True{},
          Equal.sym(Bool, Nat.is_lt(String.length(t), 0n), False{},
            below(String.length(t))), e))
    case SCon{_c, t} 1n+k:
      part.unmarked(t, k, e)

law part.walked:
  for x: String
  for +m: Nat
  for e: {Nat.is_lt(String.length(x), 1n+m) == True{} : Bool}
  {Line.scan.walked(x, Line.Octets{1n+m}) == String.length(x) : Nat}

def part.walked(x, m, e):
  match x m:
    case SNil{} _:
      {==}
    case SCon{_c, t} 0n:
      M1.eq.bit.absurd(&2, {1n+Line.scan.walked(t, Line.DataCr{})
        == 1n+String.length(t) : Nat},
        Equal.trans(Bool, False{}, Nat.is_lt(String.length(t), 0n), True{},
          Equal.sym(Bool, Nat.is_lt(String.length(t), 0n), False{},
            below(String.length(t))), e))
    case SCon{_c, t} 1n+k:
      Equal.cong(Nat, Nat, v => 1n+v,
        Line.scan.walked(t, Line.Octets{1n+k}), String.length(t),
        part.walked(t, k, e))

# --- after the data ---

# the state is one the reading stops short in
def short(s: Line.Scan) -> Bool:
  match s:
    case Line.Finished{_clean}:
      False{}
    case Line.BadSize{}:
      False{}
    case Line.Long{}:
      False{}
    case Line.Trail{_m, _total, _run}:
      False{}
    case _:
      True{}

law stays.short:
  for t: String
  {short(Line.scan.text(t, Line.Short{})) == True{} : Bool}

def stays.short(t):
  match t:
    case SNil{}:
      {==}
    case SCon{_c, rest}:
      stays.short(rest)

law torn.short:
  for t: String
  {short(Line.scan.text(t, Line.Torn{})) == True{} : Bool}

def torn.short(t):
  match t:
    case SNil{}:
      {==}
    case SCon{_c, rest}:
      stays.short(rest)

law after.lf:
  for +t: String
  for lf: Bool
  for e: {lf == False{} : Bool}
  {short(Line.scan.text(t, Line.scan.lf(lf))) == True{} : Bool}

def after.lf(t, lf, e):
  match lf:
    case False{}:
      stays.short(t)
    case True{}:
      M1.eq.bit.absurd(&2, {short(Line.scan.text(t, Line.scan.start()))
        == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))

# after data that no CR LF follows, the reading stops short
law after.other:
  for u: String
  for e: {String.starts_with(u, "\r\n") == False{} : Bool}
  {short(Line.scan.text(u, Line.DataCr{})) == True{} : Bool}

law after.cr:
  for +t: String
  for cr: Bool
  for +c: Char
  for +ec: {cr == Char.is_eq(c, '\r') : Bool}
  for e: {String.starts_with.go.if("\n", t, cr) == False{} : Bool}
  {short(Line.scan.text(t, Line.scan.cr(cr))) == True{} : Bool}

law after.second:
  for t: String
  for e: {String.starts_with(t, "\n") == False{} : Bool}
  {short(Line.scan.text(t, Line.DataLf{})) == True{} : Bool}

def after.second(t, e):
  match t:
    case SNil{}:
      {==}
    case SCon{+d, +rest}:
      after.lf(rest, Char.is_eq(d, '\n'), nil.if(rest, Char.is_eq(d, '\n'), e))

def after.cr(t, cr, c, ec, e):
  match cr:
    case True{}:
      after.second(t, e)
    case False{}:
      torn.short(t)

def after.other(u, e):
  match u:
    case SNil{}:
      {==}
    case SCon{+c, rest}:
      after.cr(rest, Char.is_eq(c, '\r'), c, {==}, e)

# after the data and its CR LF, the next size line starts
law after.crlf:
  for +w: String
  {Line.scan.text(SCon{'\r', SCon{'\n', w}}, Line.DataCr{})
    == Line.scan.text(w, Line.scan.start()) : Line.Scan}

def after.crlf(w):
  {==}
