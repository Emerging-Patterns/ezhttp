# the octets after a size line: a chunk that has all arrived is its data, a
# CR LF and the rest; one that has not stops the machine short
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../../src/chunkline.bend as Line
import ../../laws/OneOctetPerChar.bend as L1
import ../ResponseCompleteByFraming.bend as Framing
import ./BaseEqualities.bend as M1
import ./OctetTakeDrop.bend as Take
import ./ChunkAppend.bend as A
import ./ChunkData.bend as D
import ./DropNothing.bend as M2
import ./ChunkLineWhole.bend as Whole
import ./EqualMeansOne.bend as One

def crlf(s: String) -> Bool:
  String.starts_with(s, "\r\n")

law and.false:
  for b: Bool
  {Bool.and(b, False{}) == False{} : Bool}

def and.false(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law has:
  for +a: String
  for +n: Nat
  for +e: {crlf(String.drop(a, n)) == True{} : Bool}
  {Http.octs.has(a, Nat.add(n, 2n)) == True{} : Bool}

# the two characters a text that starts with CR LF starts with
law chars.crlf:
  for +c: Char
  for +d: Char
  for +w: String
  for x: Bool
  for +ex: {x == Char.is_eq(c, '\r') : Bool}
  for e: {String.starts_with.go.if("\n", SCon{d, w}, x) == True{} : Bool}
  {SCon{'\r', SCon{'\n', w}} == SCon{c, SCon{d, w}} : String}

def chars.crlf(c, d, w, x, ex, e):
  match x:
    case False{}:
      M1.eq.bit.absurd(&2, {SCon{'\r', SCon{'\n', w}} == SCon{c, SCon{d, w}}
        : String}, e)
    case True{}:
      +ec = One.char_eq_true(c, '\r', Equal.sym(Bool, True{},
        Char.is_eq(c, '\r'), ex))
      +ed = One.char_eq_true(d, '\n', Equal.trans(Bool, Char.is_eq(d, '\n'),
        String.starts_with.go.if("", w, Char.is_eq(d, '\n')), True{},
        Equal.sym(Bool, String.starts_with.go.if("", w, Char.is_eq(d, '\n')),
          Char.is_eq(d, '\n'), Whole.nil.if(w, Char.is_eq(d, '\n'))), e))
      %Equal.sym(Char, c, '\r', ec)
        : {SCon{'\r', SCon{'\n', w}} == SCon{_, SCon{d, w}} : String}
      %Equal.sym(Char, d, '\n', ed)
        : {SCon{'\r', SCon{'\n', w}} == SCon{'\r', SCon{_, w}} : String}
      {==}

law one.crlf:
  for +c: Char
  for x: Bool
  for e: {String.starts_with.go.if("\n", "", x) == True{} : Bool}
  {True{} == False{} : Bool}

def one.crlf(c, x, e):
  match x:
    case False{}:
      Equal.sym(Bool, False{}, True{}, e)
    case True{}:
      Equal.sym(Bool, False{}, True{}, e)

# a text that starts with CR LF is those and what follows
law starts.crlf:
  for t: String
  for +e: {crlf(t) == True{} : Bool}
  {SCon{'\r', SCon{'\n', String.drop(t, 2n)}} == t : String}

def starts.crlf(t, e):
  match t:
    case SNil{}:
      M1.eq.bit.absurd(&2, {SCon{'\r', SCon{'\n', String.drop("", 2n)}} == ""
        : String}, e)
    case SCon{+c, rest}:
      match rest:
        case SNil{}:
          M1.eq.bit.absurd(&2, {SCon{'\r', SCon{'\n', String.drop(SCon{c, ""},
            2n)}} == SCon{c, ""} : String},
            Equal.sym(Bool, True{}, False{},
              one.crlf(c, Char.is_eq(c, '\r'), e)))
        case SCon{+d, +w}:
          %Equal.sym(String, String.drop(w, 0n), w, M2.eq.drop_zero(w))
            : {SCon{'\r', SCon{'\n', _}} == SCon{c, SCon{d, w}} : String}
          chars.crlf(c, d, w, Char.is_eq(c, '\r'), {==}, e)

law two:
  for +c: Char
  for t: String
  for e: {crlf(SCon{c, t}) == True{} : Bool}
  {Nat.is_lt(1n+String.length(t), 2n) == False{} : Bool}

def two(c, t, e):
  match t:
    case SNil{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.sym(Bool, True{}, False{},
          one.crlf(c, Char.is_eq(c, '\r'), e)))
    case SCon{_d, w}:
      D.below(String.length(w))

# a text with a CR LF after its first n characters has n + 2 of them
law long.enough:
  for a: String
  for n: Nat
  for e: {crlf(String.drop(a, n)) == True{} : Bool}
  {Nat.is_lt(String.length(a), 2n+n) == False{} : Bool}

def long.enough(a, n, e):
  match a n:
    case SNil{} 0n:
      M1.eq.bit.absurd(&2, {Nat.is_lt(0n, 2n) == False{} : Bool}, e)
    case SNil{} 1n+_m:
      M1.eq.bit.absurd(&2, {Nat.is_lt(0n, 3n+_m) == False{} : Bool}, e)
    case SCon{+c, +t} 0n:
      two(c, t, e)
    case SCon{_c, t} 1n+m:
      long.enough(t, m, e)

law plus.two:
  for n: Nat
  {Nat.add(n, 2n) == 2n+n : Nat}

def plus.two(n):
  match n:
    case 0n:
      {==}
    case 1n+m:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(m, 2n), 2n+m, plus.two(m))

def has(a, n, e):
  %Equal.sym(Bool, Http.octs.has(a, Nat.add(n, 2n)),
    Bool.not(Nat.is_lt(Http.octs.len(a), Nat.add(n, 2n))),
    Framing.has_len(a, Nat.add(n, 2n)))
    : {_ == True{} : Bool}
  %Equal.sym(Nat, Http.octs.len(a), String.length(a), L1.octs_len(a))
    : {Bool.not(Nat.is_lt(_, Nat.add(n, 2n))) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(n, 2n), 2n+n, plus.two(n))
    : {Bool.not(Nat.is_lt(String.length(a), _)) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(String.length(a), 2n+n), False{},
    long.enough(a, n, e))
    : {Bool.not(_) == True{} : Bool}
  {==}

# a chunk is ready exactly when CR LF follows its data
law ready.and:
  for +a: String
  for +n: Nat
  for crl: Bool
  for +ec: {crl == crlf(String.drop(a, n)) : Bool}
  {Bool.and(Http.octs.has(a, Nat.add(n, 2n)), crl) == crl : Bool}

def ready.and(a, n, crl, ec):
  match crl:
    case False{}:
      and.false(Http.octs.has(a, Nat.add(n, 2n)))
    case True{}:
      %Equal.sym(Bool, Http.octs.has(a, Nat.add(n, 2n)), True{},
        has(a, n, Equal.sym(Bool, True{}, crlf(String.drop(a, n)), ec)))
        : {Bool.and(_, True{}) == True{} : Bool}
      {==}

law ready.is:
  for +a: String
  for +n: Nat
  {Http.chunks.ready(a, n) == crlf(String.drop(a, n)) : Bool}

def ready.is(a, n):
  %Equal.sym(String, Http.octs.drop(a, n), String.drop(a, n),
    L1.octs_drop(a, n))
    : {Bool.and(Http.octs.has(a, Nat.add(n, 2n)), crlf(_))
      == crlf(String.drop(a, n)) : Bool}
  ready.and(a, n, crlf(String.drop(a, n)), {==})

# --- the chunk taken apart ---

law len.take:
  for a: String
  for n: Nat
  for e: {Nat.is_lt(String.length(a), n) == False{} : Bool}
  {String.length(String.take(a, n)) == n : Nat}

def len.take(a, n, e):
  match a n:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+_m:
      M1.eq.bit.absurd(&2, {0n == 1n+_m : Nat},
        Equal.sym(Bool, True{}, False{}, e))
    case SCon{_c, _t} 0n:
      {==}
    case SCon{_c, t} 1n+m:
      Equal.cong(Nat, Nat, x => 1n+x, String.length(String.take(t, m)), m,
        len.take(t, m, e))

law drop.two:
  for a: String
  for n: Nat
  {String.drop(a, Nat.add(n, 2n)) == String.drop(String.drop(a, n), 2n)
    : String}

def drop.two(a, n):
  match a n:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+_m:
      {==}
    case SCon{_c, _t} 0n:
      {==}
    case SCon{_c, t} 1n+m:
      drop.two(t, m)

law less:
  for a: Nat
  for n: Nat
  for e: {Nat.is_lt(a, 2n+n) == False{} : Bool}
  {Nat.is_lt(a, n) == False{} : Bool}

def less(a, n, e):
  match a n:
    case 0n 0n:
      {==}
    case 0n 1n+_m:
      e
    case 1n+_k 0n:
      {==}
    case 1n+k 1n+m:
      less(k, m, e)

# a ready chunk is its data, a CR LF and the rest
law parts:
  for +a: String
  for +n: Nat
  for +e: {crlf(String.drop(a, n)) == True{} : Bool}
  {a == String.take(a, n)
    ++ SCon{'\r', SCon{'\n', String.drop(a, Nat.add(n, 2n))}} : String}

def parts(a, n, e):
  +r = String.drop(a, n)
  +w = String.drop(a, Nat.add(n, 2n))
  +er = {Equal.trans(String, SCon{'\r', SCon{'\n', w}},
    SCon{'\r', SCon{'\n', String.drop(r, 2n)}}, r,
    Equal.cong(String, String, x => SCon{'\r', SCon{'\n', x}}, w,
      String.drop(r, 2n), drop.two(a, n)),
    starts.crlf(r, e)) : {SCon{'\r', SCon{'\n', w}} == r : String}}
  Equal.trans(String, a, String.take(a, n) ++ r,
    String.take(a, n) ++ SCon{'\r', SCon{'\n', w}},
    Equal.sym(String, String.take(a, n) ++ r, a, Take.take_drop(a, n)),
    Equal.cong(String, String, x => String.take(a, n) ++ x, r,
      SCon{'\r', SCon{'\n', w}},
      Equal.sym(String, SCon{'\r', SCon{'\n', w}}, r, er)))

law size:
  for +a: String
  for +m: Nat
  for +e: {crlf(String.drop(a, 1n+m)) == True{} : Bool}
  {String.length(String.take(a, 1n+m)) == 1n+m : Nat}

def size(a, m, e):
  len.take(a, 1n+m, less(String.length(a), 1n+m,
    long.enough(a, 1n+m, e)))

# the machine over a ready chunk
law ready.text:
  for +x: String
  for +w: String
  for +m: Nat
  for +e: {String.length(x) == 1n+m : Nat}
  {Line.scan.text(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m})
    == Line.scan.text(w, Line.scan.start()) : Line.Scan}

def ready.text(x, w, m, e):
  %Equal.sym(Line.Scan,
    Line.scan.text(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m}),
    Line.scan.text(SCon{'\r', SCon{'\n', w}},
      Line.scan.text(x, Line.Octets{1n+m})),
    A.text(x, SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m}))
    : {_ == Line.scan.text(w, Line.scan.start()) : Line.Scan}
  %Equal.sym(Line.Scan, Line.scan.text(x, Line.Octets{1n+m}), Line.DataCr{},
    D.full.text(x, m, e))
    : {Line.scan.text(SCon{'\r', SCon{'\n', w}}, _)
      == Line.scan.text(w, Line.scan.start()) : Line.Scan}
  {==}

law ready.data:
  for +x: String
  for +w: String
  for +m: Nat
  for +e: {String.length(x) == 1n+m : Nat}
  {Line.scan.data(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m})
    == x ++ Line.scan.data(w, Line.scan.start()) : String}

def ready.data(x, w, m, e):
  %Equal.sym(String,
    Line.scan.data(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m}),
    Line.scan.data(x, Line.Octets{1n+m})
      ++ Line.scan.data(SCon{'\r', SCon{'\n', w}},
        Line.scan.text(x, Line.Octets{1n+m})),
    A.data(x, SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m}))
    : {_ == x ++ Line.scan.data(w, Line.scan.start()) : String}
  %Equal.sym(Line.Scan, Line.scan.text(x, Line.Octets{1n+m}), Line.DataCr{},
    D.full.text(x, m, e))
    : {Line.scan.data(x, Line.Octets{1n+m})
      ++ Line.scan.data(SCon{'\r', SCon{'\n', w}}, _)
      == x ++ Line.scan.data(w, Line.scan.start()) : String}
  %Equal.sym(String, Line.scan.data(x, Line.Octets{1n+m}), x,
    D.full.data(x, m, e))
    : {_ ++ Line.scan.data(SCon{'\r', SCon{'\n', w}}, Line.DataCr{})
      == x ++ Line.scan.data(w, Line.scan.start()) : String}
  {==}

law ready.unmarked:
  for +x: String
  for +w: String
  for +m: Nat
  for +e: {String.length(x) == 1n+m : Nat}
  {Line.scan.unmarked(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m})
    == Line.scan.unmarked(w, Line.scan.start()) : Bool}

def ready.unmarked(x, w, m, e):
  %Equal.sym(Bool,
    Line.scan.unmarked(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m}),
    Bool.and(Line.scan.unmarked(x, Line.Octets{1n+m}),
      Line.scan.unmarked(SCon{'\r', SCon{'\n', w}},
        Line.scan.text(x, Line.Octets{1n+m}))),
    A.unmarked(x, SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m}))
    : {_ == Line.scan.unmarked(w, Line.scan.start()) : Bool}
  %Equal.sym(Line.Scan, Line.scan.text(x, Line.Octets{1n+m}), Line.DataCr{},
    D.full.text(x, m, e))
    : {Bool.and(Line.scan.unmarked(x, Line.Octets{1n+m}),
      Line.scan.unmarked(SCon{'\r', SCon{'\n', w}}, _))
      == Line.scan.unmarked(w, Line.scan.start()) : Bool}
  %Equal.sym(Bool, Line.scan.unmarked(x, Line.Octets{1n+m}), True{},
    D.full.unmarked(x, m, e))
    : {Bool.and(_,
      Line.scan.unmarked(SCon{'\r', SCon{'\n', w}}, Line.DataCr{}))
      == Line.scan.unmarked(w, Line.scan.start()) : Bool}
  {==}

law ready.walked:
  for +x: String
  for +w: String
  for +m: Nat
  for +e: {String.length(x) == 1n+m : Nat}
  {Line.scan.walked(x ++ SCon{'\r', SCon{'\n', w}}, Line.Octets{1n+m})
    == Nat.add(1n+m, 2n+Line.scan.walked(w, Line.scan.start())) : Nat}

def ready.walked(x, w, m, e):
  D.full.walked(x, SCon{'\r', SCon{'\n', w}}, m, e)

# --- a chunk that is not ready ---

law stops.short:
  for +a: String
  for +m: Nat
  for +e: {crlf(String.drop(a, 1n+m)) == False{} : Bool}
  for lt: Bool
  for +el: {lt == Nat.is_lt(String.length(a), 1n+m) : Bool}
  {D.short(Line.scan.text(a, Line.Octets{1n+m})) == True{} : Bool}

def stops.short(a, m, e, lt, el):
  match lt:
    case True{}:
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}),
        Line.Octets{Nat.sub(1n+m, String.length(a))},
        D.part.text(a, m, Equal.sym(Bool, True{},
          Nat.is_lt(String.length(a), 1n+m), el)))
        : {D.short(_) == True{} : Bool}
      {==}
    case False{}:
      +x = String.take(a, 1n+m)
      +r = String.drop(a, 1n+m)
      +en = {len.take(a, 1n+m, Equal.sym(Bool, False{},
        Nat.is_lt(String.length(a), 1n+m), el))
        : {String.length(x) == 1n+m : Nat}}
      +et = {Equal.trans(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}),
        Line.scan.text(x ++ r, Line.Octets{1n+m}),
        Line.scan.text(r, Line.DataCr{}),
        Equal.cong(String, Line.Scan,
          s => Line.scan.text(s, Line.Octets{1n+m}), a, x ++ r,
          Equal.sym(String, x ++ r, a, Take.take_drop(a, 1n+m))),
        Equal.trans(Line.Scan, Line.scan.text(x ++ r, Line.Octets{1n+m}),
          Line.scan.text(r, Line.scan.text(x, Line.Octets{1n+m})),
          Line.scan.text(r, Line.DataCr{}),
          A.text(x, r, Line.Octets{1n+m}),
          Equal.cong(Line.Scan, Line.Scan, s => Line.scan.text(r, s),
            Line.scan.text(x, Line.Octets{1n+m}), Line.DataCr{},
            D.full.text(x, m, en))))
        : {Line.scan.text(a, Line.Octets{1n+m})
          == Line.scan.text(r, Line.DataCr{}) : Line.Scan}}
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}),
        Line.scan.text(r, Line.DataCr{}), et)
        : {D.short(_) == True{} : Bool}
      D.after.other(r, e)

# --- today's skip ---

def skipped(short: Bool, +a: String, +n: Nat) -> Maybe<&2, String>:
  match short:
    case True{}:
      None{}
    case False{}:
      Some{String.drop(a, n)}

law skipped.cons:
  for short: Bool
  for h: Char
  for t: String
  for m: Nat
  {skipped(short, t, m) == skipped(short, SCon{h, t}, 1n+m)
    : Maybe<&2, String>}

def skipped.cons(short, h, t, m):
  match short:
    case True{}:
      {==}
    case False{}:
      {==}

law skip:
  for n: Nat
  for s: String
  {Next.next.skip(n, s) == skipped(Nat.is_lt(String.length(s), n), s, n)
    : Maybe<&2, String>}

def skip(n, s):
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{h, _t}:
      {==}
    case 1n+_m SNil{}:
      {==}
    case 1n+ +m SCon{+h, +t}:
      Equal.trans(Maybe<&2, String>, Next.next.skip(m, t),
        skipped(Nat.is_lt(String.length(t), m), t, m),
        skipped(Nat.is_lt(1n+String.length(t), 1n+m), SCon{h, t}, 1n+m),
        skip(m, t), skipped.cons(Nat.is_lt(String.length(t), m), h, t, m))

