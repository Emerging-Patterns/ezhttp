# what today leaves after a chunked body is what follows the octets the
# machine walked, when it finished and nothing on the way was marked
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../../src/held.bend as Held
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./CutBackTogether.bend as Cut
import ./ChunkLineRun.bend as Run
import ./ChunkSizeLine.bend as Size
import ./ChunkLineVerdict.bend as V
import ./ChunkTrailer.bend as T
import ./ChunkCuts.bend as Cuts
import ./ChunkOpenLine.bend as O
import ./ChunkLineWhole.bend as Whole
import ./ChunkData.bend as D
import ./ChunkSplit.bend as Split
import ./ChunkShorter.bend as Shorter
import ./ChunkLines.bend as Lines
import ./ChunkRead.bend as R
import ./ChunkEnded.bend as E

def walked(s: String) -> Nat:
  Line.scan.walked(s, Line.scan.start())

def unmarked(s: String) -> Bool:
  Line.scan.unmarked(s, Line.scan.start())

# what is left after a body that stopped in `s`
def left(s: Line.Scan, unmarked: Bool, rest: String) -> Maybe<&2, String>:
  match s:
    case Line.Finished{clean}:
      Held.held.chunk.left(Bool.and(clean, unmarked), rest)
    case _:
      None{}

law drop.app:
  for x: String
  for +r: String
  for +k: Nat
  {String.drop(x ++ r, Nat.add(String.length(x), k)) == String.drop(r, k)
    : String}

def drop.app(x, r, k):
  match x:
    case SNil{}:
      {==}
    case SCon{_h, t}:
      drop.app(t, r, k)

# --- the trailer section ---

def stop(m: Maybe<&2, Nat>, len: Nat) -> Nat:
  match m:
    case Some{j}:
      1n+j
    case None{}:
      len

law stop.later:
  for m: Maybe<&2, Nat>
  for +len: Nat
  {1n+stop(m, len) == stop(T.later(m), 1n+len) : Nat}

def stop.later(m, len):
  match m:
    case None{}:
      {==}
    case Some{_j}:
      {==}

law walked.stuck:
  for t: String
  for +clean: Bool
  {Line.scan.walked(t, Line.Finished{clean}) == 0n : Nat}

def walked.stuck(t, clean):
  match t:
    case SNil{}:
      {==}
    case SCon{_c, _rest}:
      {==}

law walked.long:
  for t: String
  {Line.scan.walked(t, Line.Long{}) == 0n : Nat}

def walked.long(t):
  match t:
    case SNil{}:
      {==}
    case SCon{_c, _rest}:
      {==}

# the claim of the walk over a section, from the octet after this one on
def Section(+t: String, +next: Nat, +total: Nat, +run: Nat) -> Type:
  @+el: {O.long(Line.scan.text(t, Line.Trail{next, total, run})) == False{}
    : Bool} ->
    {Line.scan.walked(t, Line.Trail{next, total, run})
      == stop(T.ends(t, next), String.length(t)) : Nat}

law walked.octet:
  for done: Bool
  for +t: String
  for +next: Nat
  for +total: Nat
  for +run: Nat
  for +el: {O.long(Line.scan.text(t,
    Line.scan.done(done, next, total, run))) == False{} : Bool}
  for ih: Section(t, next, total, 1n+run)
  {1n+Line.scan.walked(t, Line.scan.done(done, next, total, run))
    == stop(T.ends.on(done, _u => T.ends(t, next)), 1n+String.length(t)) : Nat}

law walked.finish:
  for past: Bool
  for +t: String
  for +clean: Bool
  {1n+Line.scan.walked(t, Line.scan.within(past, Line.Finished{clean}))
    == 1n : Nat}

def walked.finish(past, t, clean):
  match past:
    case True{}:
      %Equal.sym(Nat, Line.scan.walked(t, Line.Long{}), 0n, walked.long(t))
        : {1n+_ == 1n : Nat}
      {==}
    case False{}:
      %Equal.sym(Nat, Line.scan.walked(t, Line.Finished{clean}), 0n,
        walked.stuck(t, clean))
        : {1n+_ == 1n : Nat}
      {==}

law walked.going:
  for past: Bool
  for +t: String
  for +next: Nat
  for +total: Nat
  for +run: Nat
  for el: {O.long(Line.scan.text(t,
    Line.scan.going(past, next, total, 1n+run))) == False{} : Bool}
  for ih: Section(t, next, total, 1n+run)
  {1n+Line.scan.walked(t, Line.scan.going(past, next, total, 1n+run))
    == stop(T.later(T.ends(t, next)), 1n+String.length(t)) : Nat}

def walked.going(past, t, next, total, run, el, ih):
  match past:
    case True{}:
      M1.eq.bit.absurd(&2, {1n+Line.scan.walked(t, Line.Long{})
          == stop(T.later(T.ends(t, next)), 1n+String.length(t)) : Nat},
        Equal.trans(Bool, False{}, O.long(Line.scan.text(t, Line.Long{})),
          True{}, Equal.sym(Bool, O.long(Line.scan.text(t, Line.Long{})),
            False{}, el),
          Equal.cong(Line.Scan, Bool, v => O.long(v),
            Line.scan.text(t, Line.Long{}), Line.Long{}, T.stuck.long(t))))
    case False{}:
      Equal.trans(Nat,
        1n+Line.scan.walked(t, Line.Trail{next, total, 1n+run}),
        1n+stop(T.ends(t, next), String.length(t)),
        stop(T.later(T.ends(t, next)), 1n+String.length(t)),
        Equal.cong(Nat, Nat, v => 1n+v,
          Line.scan.walked(t, Line.Trail{next, total, 1n+run}),
          stop(T.ends(t, next), String.length(t)), ih(el)),
        stop.later(T.ends(t, next), String.length(t)))

def walked.octet(done, t, next, total, run, el, ih):
  match done:
    case True{}:
      walked.finish(Nat.is_lt(65536n, total), t, Nat.is_eq(run, 1n))
    case False{}:
      walked.going(Nat.is_le(65536n, total), t, next, total, run, el, ih)

law walked.trail:
  for t: String
  for +k: Nat
  for +total: Nat
  for +run: Nat
  Section(t, k, total, run)

def walked.trail(t, k, total, run):
  match t:
    case SNil{}:
      +_el => {==}
    case SCon{+c, +rest}:
      +next = T.after(k, c)
      +el => walked.octet(Nat.is_eq(next, 4n), rest, next, 1n+total, run, el,
        walked.trail(rest, next, 1n+total, 1n+run))

# no state of a trailer section is marked
law unmarked.trailing:
  for a: String
  for +s: Line.Scan
  for +e: {R.trailing(s) == True{} : Bool}
  {Line.scan.unmarked(a, s) == True{} : Bool}

law not.marked:
  for s: Line.Scan
  for e: {R.trailing(s) == True{} : Bool}
  {Line.scan.marked(s) == False{} : Bool}

def not.marked(s, e):
  match s:
    case Line.Trail{_m, _total, _run}:
      {==}
    case Line.Finished{_clean}:
      {==}
    case Line.Long{}:
      {==}
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      M1.eq.bit.absurd(&2, {Line.scan.marked(s) == False{} : Bool}, e)
    case Line.Octets{_left}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.BadSize{}:
      {==}
    case Line.Short{}:
      {==}

def unmarked.trailing(a, s, e):
  match a:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      +next = Line.scan.octet(s, c)
      +en = {R.octet.trailing(s, c, e) : {R.trailing(next) == True{} : Bool}}
      %Equal.sym(Bool, Line.scan.marked(next), False{}, not.marked(next, en))
        : {Bool.and(Bool.not(_), Line.scan.unmarked(t, next)) == True{} : Bool}
      unmarked.trailing(t, next, en)

# a finished section within its limit leaves what follows it, when it was
# the blank line alone
law and.true:
  for b: Bool
  {Bool.and(b, True{}) == b : Bool}

def and.true(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law left.finished:
  for past: Bool
  for +clean: Bool
  for +r: String
  for el: {O.long(T.finished(past, clean)) == False{} : Bool}
  {left(T.finished(past, clean), True{}, r)
    == Held.held.chunk.left(clean, r) : Maybe<&2, String>}

def left.finished(past, clean, r, el):
  match past:
    case True{}:
      M1.eq.bit.absurd(&2, {None{} == Held.held.chunk.left(clean, r)
          : Maybe<&2, String>}, Equal.sym(Bool, True{}, False{}, el))
    case False{}:
      %Equal.sym(Bool, Bool.and(clean, True{}), clean, and.true(clean))
        : {Held.held.chunk.left(_, r) == Held.held.chunk.left(clean, r)
          : Maybe<&2, String>}
      {==}

law left.going:
  for past: Bool
  for +k: Nat
  for +total: Nat
  for +run: Nat
  for +r: String
  {left(T.going(past, k, total, run), True{}, r) == None{}
    : Maybe<&2, String>}

def left.going(past, k, total, run, r):
  match past:
    case True{}:
      {==}
    case False{}:
      {==}

# the section's end against today's blank line right after the last chunk
law trail.left:
  for +a: String
  for +total: Nat
  for +last: Nat
  for blank: Bool
  for +eb: {blank == Split.crlf(a) : Bool}
  for x: Maybe<&2, Nat>
  for +ex: {x == T.ends(a, 2n) : Maybe<&2, Nat>}
  for +el: {O.long(T.said(x, last, total, 0n, String.length(a))) == False{}
    : Bool}
  {left(T.said(x, last, total, 0n, String.length(a)), True{},
      String.drop(a, stop(x, String.length(a))))
    == Next.next.crlf(a, blank) : Maybe<&2, String>}

law claim.of:
  for +a: String
  for +x: Maybe<&2, Nat>
  for +m: Maybe<&2, Nat>
  for +ex: {x == T.ends(a, 2n) : Maybe<&2, Nat>}
  for +er: {Split.crlf(a) == False{} : Bool}
  for +em: {m == Cuts.at(a) : Maybe<&2, Nat>}
  {Cuts.from(T.later(T.later(m))) == T.more(2n, x) : Maybe<&2, Nat>}

def claim.of(a, x, m, ex, er, em):
  +n = Cuts.at(a)
  +ec = {Equal.cong(Bool, Maybe<&2, Nat>,
    v => Cuts.at.on(v, _u => Cuts.at(SCon{'\n', a})), Split.crlf(a), False{},
    er)
    : {Cuts.at(SCon{'\r', SCon{'\n', a}}) == T.later(T.later(n))
      : Maybe<&2, Nat>}}
  +eq = {Equal.trans(Maybe<&2, Nat>, Cuts.from(T.later(T.later(n))),
    Cuts.from(Cuts.at(SCon{'\r', SCon{'\n', a}})), T.more(2n, T.ends(a, 2n)),
    Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => Cuts.from(v),
      T.later(T.later(n)), Cuts.at(SCon{'\r', SCon{'\n', a}}),
      Equal.sym(Maybe<&2, Nat>, Cuts.at(SCon{'\r', SCon{'\n', a}}),
        T.later(T.later(n)), ec)),
    Cuts.find.lf2(a))
    : {Cuts.from(T.later(T.later(n))) == T.more(2n, T.ends(a, 2n))
      : Maybe<&2, Nat>}}
  Equal.trans(Maybe<&2, Nat>, Cuts.from(T.later(T.later(m))),
    Cuts.from(T.later(T.later(n))), T.more(2n, x),
    Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>,
      v => Cuts.from(T.later(T.later(v))), m, n, em),
    Equal.trans(Maybe<&2, Nat>, Cuts.from(T.later(T.later(n))),
      T.more(2n, T.ends(a, 2n)), T.more(2n, x), eq,
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, v => T.more(2n, v),
        T.ends(a, 2n), x, Equal.sym(Maybe<&2, Nat>, x, T.ends(a, 2n), ex))))

# found further on than the blank line: not clean, as today has no CR LF here
law later.left:
  for +a: String
  for +total: Nat
  for +last: Nat
  for +x: Maybe<&2, Nat>
  for +ex: {x == T.ends(a, 2n) : Maybe<&2, Nat>}
  for +er: {Split.crlf(a) == False{} : Bool}
  for m: Maybe<&2, Nat>
  for +em: {m == Cuts.at(a) : Maybe<&2, Nat>}
  for +el: {O.long(T.said(x, last, total, 0n, String.length(a))) == False{}
    : Bool}
  {left(T.said(x, last, total, 0n, String.length(a)), True{},
      String.drop(a, stop(x, String.length(a)))) == None{}
    : Maybe<&2, String>}

def later.left(a, total, last, x, ex, er, m, em, el):
  match m:
    case None{}:
      +en = {Lines.trailer.none(None{}, x,
        claim.of(a, x, None{}, ex, er, em), {==}) : {x == None{}
          : Maybe<&2, Nat>}}
      %Equal.sym(Maybe<&2, Nat>, x, None{}, en)
        : {left(T.said(_, last, total, 0n, String.length(a)), True{},
          String.drop(a, stop(_, String.length(a)))) == None{}
          : Maybe<&2, String>}
      left.going(Nat.is_le(65536n, Nat.add(total, String.length(a))), last,
        Nat.add(total, String.length(a)), String.length(a),
        String.drop(a, String.length(a)))
    case Some{+k}:
      +es = {Lines.trailer.some(x, k, claim.of(a, x, Some{k}, ex, er, em))
        : {x == Some{3n+k} : Maybe<&2, Nat>}}
      +past = Nat.is_lt(65536n, Nat.add(1n+total, 3n+k))
      +el2 = {Equal.trans(Bool, O.long(T.finished(past, False{})),
        O.long(T.said(x, last, total, 0n, String.length(a))), False{},
        Equal.cong(Maybe<&2, Nat>, Bool,
          v => O.long(T.said(v, last, total, 0n, String.length(a))),
          Some{3n+k}, x, Equal.sym(Maybe<&2, Nat>, x, Some{3n+k}, es)), el)
        : {O.long(T.finished(past, False{})) == False{} : Bool}}
      %Equal.sym(Maybe<&2, Nat>, x, Some{3n+k}, es)
        : {left(T.said(_, last, total, 0n, String.length(a)), True{},
          String.drop(a, stop(_, String.length(a)))) == None{}
          : Maybe<&2, String>}
      left.finished(past, False{}, String.drop(a, 4n+k), el2)

def trail.left(a, total, last, blank, eb, x, ex, el):
  match blank:
    case True{}:
      +w = String.drop(a, 2n)
      +ea = {Split.starts.crlf(a, Equal.sym(Bool, True{}, Split.crlf(a), eb))
        : {SCon{'\r', SCon{'\n', w}} == a : String}}
      +one = {Equal.trans(Maybe<&2, Nat>, x, T.ends(a, 2n), Some{1n}, ex,
        Equal.cong(String, Maybe<&2, Nat>, v => T.ends(v, 2n), a,
          SCon{'\r', SCon{'\n', w}},
          Equal.sym(String, SCon{'\r', SCon{'\n', w}}, a, ea)))
        : {x == Some{1n} : Maybe<&2, Nat>}}
      +past = Nat.is_lt(65536n, Nat.add(1n+total, 1n))
      +el2 = {Equal.trans(Bool, O.long(T.finished(past, True{})),
        O.long(T.said(x, last, total, 0n, String.length(a))), False{},
        Equal.cong(Maybe<&2, Nat>, Bool,
          v => O.long(T.said(v, last, total, 0n, String.length(a))), Some{1n},
          x, Equal.sym(Maybe<&2, Nat>, x, Some{1n}, one)), el)
        : {O.long(T.finished(past, True{})) == False{} : Bool}}
      %Equal.sym(Maybe<&2, Nat>, x, Some{1n}, one)
        : {left(T.said(_, last, total, 0n, String.length(a)), True{},
          String.drop(a, stop(_, String.length(a))))
          == Some{String.drop(a, 2n)} : Maybe<&2, String>}
      left.finished(past, True{}, String.drop(a, 2n), el2)
    case False{}:
      later.left(a, total, last, x, ex,
        Equal.sym(Bool, False{}, Split.crlf(a), eb), Cuts.at(a), {==}, el)

# --- chunk by chunk ---

def Walk(g: Nat) -> Type:
  @+s: String -> @+e: {Nat.is_lt(String.length(s), g) == True{} : Bool} ->
    @+el: {O.long(R.state(s)) == False{} : Bool} ->
    {Next.next.chunks(g, s)
      == left(R.state(s), unmarked(s), String.drop(s, walked(s)))
      : Maybe<&2, String>}

# a state that stops short leaves nothing
law left.short:
  for s: Line.Scan
  for +u: Bool
  for +r: String
  for e: {D.short(s) == True{} : Bool}
  {None{} == left(s, u, r) : Maybe<&2, String>}

def left.short(s, u, r, e):
  match s:
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.Octets{_left}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.Short{}:
      {==}
    case Line.Long{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      {==}
    case Line.Finished{_clean}:
      M1.eq.bit.absurd(&2, {None{}
          == Held.held.chunk.left(Bool.and(_clean, u), r)
          : Maybe<&2, String>}, e)
    case Line.BadSize{}:
      {==}

# a marked body leaves nothing
law left.marked:
  for s: Line.Scan
  for +r: String
  {left(s, False{}, r) == None{} : Maybe<&2, String>}

def left.marked(s, r):
  match s:
    case Line.Finished{clean}:
      match clean:
        case True{}:
          {==}
        case False{}:
          {==}
    case Line.Size{_p, _n, _d, _len, _cr, _odd}:
      {==}
    case Line.Octets{_left}:
      {==}
    case Line.DataCr{}:
      {==}
    case Line.DataLf{}:
      {==}
    case Line.Torn{}:
      {==}
    case Line.Trail{_m, _total, _run}:
      {==}
    case Line.BadSize{}:
      {==}
    case Line.Long{}:
      {==}
    case Line.Short{}:
      {==}

# today's skip and CR LF over a chunk that is not ready find nothing
law line.none:
  for +a: String
  for +n: Nat
  for +e: {Split.crlf(String.drop(a, n)) == False{} : Bool}
  for short: Bool
  {Next.next.then(Split.skipped(short, a, n), s => Next.next.line(s)) == None{}
    : Maybe<&2, String>}

def line.none(a, n, e, short):
  match short:
    case True{}:
      {==}
    case False{}:
      +r = String.drop(a, n)
      %Equal.sym(Bool, String.starts_with(r, "\r\n"), False{}, e)
        : {Next.next.crlf(r, _) == None{} : Maybe<&2, String>}
      {==}

# a chunk of one octet or more
law some.next:
  for +b: String
  for +a: String
  for n: Nat
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for +en: {O.long(Line.scan.text(a, Line.Octets{n})) == False{} : Bool}
  for ih: Walk(g)
  for ez: {False{} == Nat.is_eq(n, 0n) : Bool}
  for ready: Bool
  for +er: {ready == Split.crlf(String.drop(a, n)) : Bool}
  {Next.next.then(Next.next.then(Next.next.skip(n, a),
      s => Next.next.line(s)), t => Next.next.chunks(g, t))
    == left(Line.scan.text(a, Line.Octets{n}),
      Line.scan.unmarked(a, Line.Octets{n}),
      String.drop(a, Line.scan.walked(a, Line.Octets{n})))
    : Maybe<&2, String>}

def some.next(b, a, n, g, el, en, ih, ez, ready, er):
  match n ready:
    case 0n _:
      M1.eq.bit.absurd(&2, {Next.next.then(Next.next.then(
            Next.next.skip(0n, a), s => Next.next.line(s)),
          t => Next.next.chunks(g, t))
        == left(Line.scan.text(a, Line.Octets{0n}),
          Line.scan.unmarked(a, Line.Octets{0n}),
          String.drop(a, Line.scan.walked(a, Line.Octets{0n})))
        : Maybe<&2, String>}, ez)
    case 1n+ +m False{}:
      +none = {Equal.trans(Maybe<&2, String>,
        Next.next.then(Next.next.skip(1n+m, a), s => Next.next.line(s)),
        Next.next.then(Split.skipped(Nat.is_lt(String.length(a), 1n+m), a,
          1n+m), s => Next.next.line(s)), None{},
        Equal.cong(Maybe<&2, String>, Maybe<&2, String>,
          v => Next.next.then(v, s => Next.next.line(s)),
          Next.next.skip(1n+m, a),
          Split.skipped(Nat.is_lt(String.length(a), 1n+m), a, 1n+m),
          Split.skip(1n+m, a)),
        line.none(a, 1n+m, Equal.sym(Bool, False{},
          Split.crlf(String.drop(a, 1n+m)), er),
          Nat.is_lt(String.length(a), 1n+m)))
        : {Next.next.then(Next.next.skip(1n+m, a), s => Next.next.line(s))
          == None{} : Maybe<&2, String>}}
      %Equal.sym(Maybe<&2, String>,
        Next.next.then(Next.next.skip(1n+m, a), s => Next.next.line(s)),
        None{}, none)
        : {Next.next.then(_, t => Next.next.chunks(g, t))
          == left(Line.scan.text(a, Line.Octets{1n+m}),
            Line.scan.unmarked(a, Line.Octets{1n+m}),
            String.drop(a, Line.scan.walked(a, Line.Octets{1n+m})))
          : Maybe<&2, String>}
      left.short(Line.scan.text(a, Line.Octets{1n+m}),
        Line.scan.unmarked(a, Line.Octets{1n+m}),
        String.drop(a, Line.scan.walked(a, Line.Octets{1n+m})),
        Split.stops.short(a, m, Equal.sym(Bool, False{},
          Split.crlf(String.drop(a, 1n+m)), er),
          Nat.is_lt(String.length(a), 1n+m), {==}))
    case 1n+ +m True{}:
      +x = String.take(a, 1n+m)
      +w = String.drop(a, Nat.add(1n+m, 2n))
      +e = {Equal.sym(Bool, True{}, Split.crlf(String.drop(a, 1n+m)), er)
        : {Split.crlf(String.drop(a, 1n+m)) == True{} : Bool}}
      +ea = {Split.parts(a, 1n+m, e)
        : {a == x ++ SCon{'\r', SCon{'\n', w}} : String}}
      +es = {Split.size(a, m, e) : {String.length(x) == 1n+m : Nat}}
      +full = x ++ SCon{'\r', SCon{'\n', w}}
      +et = {Equal.trans(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}),
        Line.scan.text(full, Line.Octets{1n+m}), R.state(w),
        Equal.cong(String, Line.Scan,
          v => Line.scan.text(v, Line.Octets{1n+m}), a, full, ea),
        Split.ready.text(x, w, m, es))
        : {Line.scan.text(a, Line.Octets{1n+m}) == R.state(w) : Line.Scan}}
      +eu = {Equal.trans(Bool, Line.scan.unmarked(a, Line.Octets{1n+m}),
        Line.scan.unmarked(full, Line.Octets{1n+m}), unmarked(w),
        Equal.cong(String, Bool,
          v => Line.scan.unmarked(v, Line.Octets{1n+m}), a, full, ea),
        Split.ready.unmarked(x, w, m, es))
        : {Line.scan.unmarked(a, Line.Octets{1n+m}) == unmarked(w) : Bool}}
      +ed = {Equal.trans(Nat, Line.scan.walked(a, Line.Octets{1n+m}),
        Line.scan.walked(full, Line.Octets{1n+m}),
        Nat.add(1n+m, 2n+walked(w)),
        Equal.cong(String, Nat,
          v => Line.scan.walked(v, Line.Octets{1n+m}), a, full, ea),
        Split.ready.walked(x, w, m, es))
        : {Line.scan.walked(a, Line.Octets{1n+m})
          == Nat.add(1n+m, 2n+walked(w)) : Nat}}
      +drop = {Equal.trans(String,
        String.drop(full, Nat.add(String.length(x), 2n+walked(w))),
        String.drop(SCon{'\r', SCon{'\n', w}}, 2n+walked(w)),
        String.drop(w, walked(w)),
        drop.app(x, SCon{'\r', SCon{'\n', w}}, 2n+walked(w)), {==})
        : {String.drop(full, Nat.add(String.length(x), 2n+walked(w)))
          == String.drop(w, walked(w)) : String}}
      +drop2 = {Equal.trans(String,
        String.drop(a, Nat.add(1n+m, 2n+walked(w))),
        String.drop(full, Nat.add(String.length(x), 2n+walked(w))),
        String.drop(w, walked(w)),
        Equal.trans(String, String.drop(a, Nat.add(1n+m, 2n+walked(w))),
          String.drop(full, Nat.add(1n+m, 2n+walked(w))),
          String.drop(full, Nat.add(String.length(x), 2n+walked(w))),
          Equal.cong(String, String,
            v => String.drop(v, Nat.add(1n+m, 2n+walked(w))), a, full, ea),
          Equal.cong(Nat, String,
            v => String.drop(full, Nat.add(v, 2n+walked(w))), 1n+m,
            String.length(x), Equal.sym(Nat, String.length(x), 1n+m, es))),
        drop)
        : {String.drop(a, Nat.add(1n+m, 2n+walked(w)))
          == String.drop(w, walked(w)) : String}}
      +ew = {Equal.trans(Bool, O.long(R.state(w)),
        O.long(Line.scan.text(a, Line.Octets{1n+m})), False{},
        Equal.cong(Line.Scan, Bool, v => O.long(v), R.state(w),
          Line.scan.text(a, Line.Octets{1n+m}),
          Equal.sym(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}),
            R.state(w), et)), en) : {O.long(R.state(w)) == False{} : Bool}}
      +has = {Split.less(String.length(a), 1n+m,
        Split.long.enough(a, 1n+m, e))
        : {Nat.is_lt(String.length(a), 1n+m) == False{} : Bool}}
      +r = String.drop(a, 1n+m)
      +two = String.drop(r, 2n)
      +ew2 = {Equal.sym(String, w, two, Split.drop.two(a, 1n+m))
        : {two == w : String}}
      +skip = {Equal.trans(Maybe<&2, String>, Next.next.skip(1n+m, a),
        Split.skipped(Nat.is_lt(String.length(a), 1n+m), a, 1n+m), Some{r},
        Split.skip(1n+m, a),
        Equal.cong(Bool, Maybe<&2, String>, v => Split.skipped(v, a, 1n+m),
          Nat.is_lt(String.length(a), 1n+m), False{}, has))
        : {Next.next.skip(1n+m, a) == Some{r} : Maybe<&2, String>}}
      %Equal.sym(Maybe<&2, String>, Next.next.skip(1n+m, a), Some{r}, skip)
        : {Next.next.then(Next.next.then(_, s => Next.next.line(s)),
            t => Next.next.chunks(g, t))
          == left(Line.scan.text(a, Line.Octets{1n+m}),
            Line.scan.unmarked(a, Line.Octets{1n+m}),
            String.drop(a, Line.scan.walked(a, Line.Octets{1n+m})))
          : Maybe<&2, String>}
      %Equal.sym(Bool, String.starts_with(r, "\r\n"), True{}, e)
        : {Next.next.then(Next.next.crlf(r, _),
            t => Next.next.chunks(g, t))
          == left(Line.scan.text(a, Line.Octets{1n+m}),
            Line.scan.unmarked(a, Line.Octets{1n+m}),
            String.drop(a, Line.scan.walked(a, Line.Octets{1n+m})))
          : Maybe<&2, String>}
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.Octets{1n+m}), R.state(w),
        et)
        : {Next.next.chunks(g, two)
          == left(_, Line.scan.unmarked(a, Line.Octets{1n+m}),
            String.drop(a, Line.scan.walked(a, Line.Octets{1n+m})))
          : Maybe<&2, String>}
      %Equal.sym(Bool, Line.scan.unmarked(a, Line.Octets{1n+m}), unmarked(w),
        eu)
        : {Next.next.chunks(g, two)
          == left(R.state(w), _,
            String.drop(a, Line.scan.walked(a, Line.Octets{1n+m})))
          : Maybe<&2, String>}
      %Equal.sym(Nat, Line.scan.walked(a, Line.Octets{1n+m}),
        Nat.add(1n+m, 2n+walked(w)), ed)
        : {Next.next.chunks(g, two)
          == left(R.state(w), unmarked(w), String.drop(a, _))
          : Maybe<&2, String>}
      %Equal.sym(String, String.drop(a, Nat.add(1n+m, 2n+walked(w))),
        String.drop(w, walked(w)), drop2)
        : {Next.next.chunks(g, two)
          == left(R.state(w), unmarked(w), _) : Maybe<&2, String>}
      %Equal.sym(String, two, w, ew2)
        : {Next.next.chunks(g, _)
          == left(R.state(w), unmarked(w), String.drop(w, walked(w)))
          : Maybe<&2, String>}
      ih(w, Shorter.next(b, a, Nat.add(1n+m, 2n), g, el), ew)

law walked.of:
  for +a: String
  for +total: Nat
  for +en: {O.long(Line.scan.text(a, Line.Trail{2n, total, 0n})) == False{}
    : Bool}
  {Line.scan.walked(a, Line.Trail{2n, total, 0n})
    == stop(T.ends(a, 2n), String.length(a)) : Nat}

law walked.use:
  for +a: String
  for +total: Nat
  for sec: Section(a, 2n, total, 0n)
  for +en: {O.long(Line.scan.text(a, Line.Trail{2n, total, 0n})) == False{}
    : Bool}
  {Line.scan.walked(a, Line.Trail{2n, total, 0n})
    == stop(T.ends(a, 2n), String.length(a)) : Nat}

def walked.use(a, total, sec, en):
  sec(en)

def walked.of(a, total, en):
  walked.use(a, total, walked.trail(a, 2n, total, 0n), en)

# the last chunk
law zero.next:
  for +a: String
  for +total: Nat
  for past: Bool
  for +ep: {past == Nat.is_le(65536n, total) : Bool}
  for +en: {O.long(Line.scan.text(a,
      Line.scan.going(past, 2n, total, 0n))) == False{} : Bool}
  {Next.next.line(a) == left(
      Line.scan.text(a, Line.scan.going(past, 2n, total, 0n)),
      Line.scan.unmarked(a, Line.scan.going(past, 2n, total, 0n)),
      String.drop(a, Line.scan.walked(a,
        Line.scan.going(past, 2n, total, 0n)))) : Maybe<&2, String>}

def zero.next(a, total, past, ep, en):
  match past:
    case True{}:
      M1.eq.bit.absurd(&2, {Next.next.line(a) == left(
            Line.scan.text(a, Line.Long{}), Line.scan.unmarked(a, Line.Long{}),
            String.drop(a, Line.scan.walked(a, Line.Long{})))
          : Maybe<&2, String>},
        Equal.trans(Bool, False{}, O.long(Line.scan.text(a, Line.Long{})),
          True{}, Equal.sym(Bool, O.long(Line.scan.text(a, Line.Long{})),
            False{}, en),
          Equal.cong(Line.Scan, Bool, v => O.long(v),
            Line.scan.text(a, Line.Long{}), Line.Long{}, T.stuck.long(a))))
    case False{}:
      +s = {Line.Trail{2n, total, 0n} : Line.Scan}
      +x = T.ends(a, 2n)
      +last = T.last(a, 2n)
      +said = T.said(x, last, total, 0n, String.length(a))
      +er = {T.run(a, 2n, total, 0n, ep)
        : {Line.scan.text(a, s) == said : Line.Scan}}
      +el = {Equal.trans(Bool, O.long(said), O.long(Line.scan.text(a, s)),
        False{}, Equal.cong(Line.Scan, Bool, v => O.long(v), said,
          Line.scan.text(a, s),
          Equal.sym(Line.Scan, Line.scan.text(a, s), said, er)), en)
        : {O.long(said) == False{} : Bool}}
      %Equal.sym(Line.Scan, Line.scan.text(a, s), said, er)
        : {Next.next.line(a) == left(_, Line.scan.unmarked(a, s),
          String.drop(a, Line.scan.walked(a, s))) : Maybe<&2, String>}
      %Equal.sym(Bool, Line.scan.unmarked(a, s), True{},
        unmarked.trailing(a, s, {==}))
        : {Next.next.line(a) == left(said, _,
          String.drop(a, Line.scan.walked(a, s))) : Maybe<&2, String>}
      %Equal.sym(Nat, Line.scan.walked(a, s), stop(x, String.length(a)),
        walked.of(a, total, en))
        : {Next.next.line(a) == left(said, True{}, String.drop(a, _))
          : Maybe<&2, String>}
      Equal.sym(Maybe<&2, String>,
        left(said, True{}, String.drop(a, stop(x, String.length(a)))),
        Next.next.line(a),
        trail.left(a, total, last, Split.crlf(a), {==}, x, {==}, el))

law zero.n:
  for n: Nat
  for +a: String
  for +g: Nat
  for ez: {True{} == Nat.is_eq(n, 0n) : Bool}
  {Next.next.chunk(n, a, t => Next.next.chunks(g, t)) == Next.next.line(a)
    : Maybe<&2, String>}

def zero.n(n, a, g, ez):
  match n:
    case 0n:
      {==}
    case 1n+_m:
      M1.eq.bit.absurd(&2, {Next.next.chunk(1n+_m, a,
          t => Next.next.chunks(g, t)) == Next.next.line(a)
          : Maybe<&2, String>}, Equal.sym(Bool, True{}, False{}, ez))

law some.n:
  for +b: String
  for +a: String
  for n: Nat
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for +en: {O.long(Line.scan.text(a, Line.Octets{n})) == False{} : Bool}
  for ih: Walk(g)
  for ez: {False{} == Nat.is_eq(n, 0n) : Bool}
  {Next.next.chunk(n, a, t => Next.next.chunks(g, t))
    == left(Line.scan.text(a, Line.Octets{n}),
      Line.scan.unmarked(a, Line.Octets{n}),
      String.drop(a, Line.scan.walked(a, Line.Octets{n})))
    : Maybe<&2, String>}

def some.n(b, a, n, g, el, en, ih, ez):
  match n:
    case 0n:
      M1.eq.bit.absurd(&2, {Next.next.chunk(0n, a,
          t => Next.next.chunks(g, t))
        == left(Line.scan.text(a, Line.Octets{0n}),
          Line.scan.unmarked(a, Line.Octets{0n}),
          String.drop(a, Line.scan.walked(a, Line.Octets{0n})))
        : Maybe<&2, String>}, ez)
    case 1n+ +m:
      some.next(b, a, 1n+m, g, el, en, ih, ez,
        Split.crlf(String.drop(a, 1n+m)), {==})

# a size line, once today has read it and found it a size and nothing else
law size.next:
  for +b: String
  for +a: String
  for +n: Nat
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for zero: Bool
  for +ez: {zero == Nat.is_eq(n, 0n) : Bool}
  for +en: {O.long(Line.scan.text(a, V.sized(zero, n, String.length(b))))
    == False{} : Bool}
  {Next.next.chunk(n, a, t => Next.next.chunks(g, t))
    == left(Line.scan.text(a, V.sized(zero, n, String.length(b))),
      Line.scan.unmarked(a, V.sized(zero, n, String.length(b))),
      String.drop(a, Line.scan.walked(a,
        V.sized(zero, n, String.length(b))))) : Maybe<&2, String>}

def size.next(b, a, n, g, el, ih, zero, ez, en):
  match zero:
    case True{}:
      +total = {2n+String.length(b) : Nat}
      +s = {V.sized(True{}, n, String.length(b)) : Line.Scan}
      Equal.trans(Maybe<&2, String>,
        Next.next.chunk(n, a, t => Next.next.chunks(g, t)), Next.next.line(a),
        left(Line.scan.text(a, s), Line.scan.unmarked(a, s),
          String.drop(a, Line.scan.walked(a, s))),
        zero.n(n, a, g, ez),
        zero.next(a, total, Nat.is_le(65536n, total), {==}, en))
    case False{}:
      some.n(b, a, n, g, el, en, ih, ez)

# what a size line says when its size reads: marked exactly when it is not
# all hex digits
law odd.got:
  for +f: Line.Scan
  for +n: Nat
  for +marked: Bool
  for sizeless: Bool
  for e: {Size.sized(Bool.not(sizeless), Run.n.of(f), Run.odd.of(f))
    == Size.Ok{n, marked} : Size.Got}
  {Run.odd.of(f) == marked : Bool}

def odd.got(f, n, marked, sizeless, e):
  match sizeless:
    case True{}:
      M1.eq.bit.absurd(&2, {Run.odd.of(f) == marked : Bool},
        Equal.cong(Size.Got, Bool, v => V.got.ok(v), Size.Bad{},
          Size.Ok{n, marked}, e))
    case False{}:
      Equal.cong(Size.Got, Bool, v => V.got.odd(v),
        Size.Ok{Run.n.of(f), Run.odd.of(f)}, Size.Ok{n, marked}, e)

law odd:
  for +b: String
  for +well: {Http.hex.well(Http.chunks.token(b)) == True{} : Bool}
  {Run.odd.of(Run.chars(b, Line.scan.start())) == Bool.not(Size.all(b))
    : Bool}

def odd(b, well):
  +f = Run.chars(b, Line.scan.start())
  +t = Size.lead(b)
  +marked = Bool.not(Size.all(b))
  +go = Http.hex.go(t, 0n)
  +ew = {Equal.trans(Bool, Http.hex.well(t),
    Http.hex.well(Http.chunks.token(b)), True{},
    Equal.cong(String, Bool, v => Http.hex.well(v), t, Http.chunks.token(b),
      Equal.sym(String, Http.chunks.token(b), t, V.token(b))), well)
    : {Http.hex.well(t) == True{} : Bool}}
  +eo = {Equal.trans(Size.Got, Size.outcome(f), Size.said(t, marked),
    Size.Ok{go, marked}, Size.whole(b, 0n, False{}),
    Equal.cong(Bool, Size.Got, v => Size.sized(v, go, marked),
      Http.hex.well(t), True{}, ew))
    : {Size.outcome(f) == Size.Ok{go, marked} : Size.Got}}
  odd.got(f, go, marked, Line.scan.sizeless(Run.phase.of(f)), eo)

# today's two questions of a size line, when its size reads
law plain.all:
  for b: String
  for +well: {Http.hex.well(Http.chunks.token(b)) == True{} : Bool}
  {Http.hex.digits(b) == Size.all(b) : Bool}

def plain.all(b, well):
  match b:
    case SNil{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool}, well)
    case SCon{_h, _t}:
      {==}

# the size line is a size and nothing else
law clean.next:
  for +b: String
  for +a: String
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for all: Bool
  for +en: {O.long(Line.scan.text(a, V.sized(Nat.is_eq(Http.hexlen(b), 0n),
    Http.hexlen(b), String.length(b)))) == False{} : Bool}
  {Next.next.size(all, b, a, t => Next.next.chunks(g, t))
    == left(Line.scan.text(a, V.sized(Nat.is_eq(Http.hexlen(b), 0n),
        Http.hexlen(b), String.length(b))),
      Bool.and(all, Line.scan.unmarked(a, V.sized(
        Nat.is_eq(Http.hexlen(b), 0n), Http.hexlen(b), String.length(b)))),
      String.drop(a, Line.scan.walked(a, V.sized(
        Nat.is_eq(Http.hexlen(b), 0n), Http.hexlen(b), String.length(b)))))
    : Maybe<&2, String>}

def clean.next(b, a, g, el, ih, all, en):
  match all:
    case True{}:
      size.next(b, a, Http.hexlen(b), g, el, ih,
        Nat.is_eq(Http.hexlen(b), 0n), {==}, en)
    case False{}:
      Equal.sym(Maybe<&2, String>, left(Line.scan.text(a, V.sized(
            Nat.is_eq(Http.hexlen(b), 0n), Http.hexlen(b), String.length(b))),
          False{}, String.drop(a, Line.scan.walked(a, V.sized(
            Nat.is_eq(Http.hexlen(b), 0n), Http.hexlen(b),
            String.length(b))))), None{},
        left.marked(Line.scan.text(a, V.sized(Nat.is_eq(Http.hexlen(b), 0n),
          Http.hexlen(b), String.length(b))),
          String.drop(a, Line.scan.walked(a, V.sized(
            Nat.is_eq(Http.hexlen(b), 0n), Http.hexlen(b),
            String.length(b))))))

law not.not:
  for b: Bool
  {Bool.not(Bool.not(b)) == b : Bool}

def not.not(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a size line within its limit, its size read or not
law well.next:
  for +b: String
  for +a: String
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for well: Bool
  for +ew: {well == Http.hex.well(Http.chunks.token(b)) : Bool}
  for +en: {O.long(Line.scan.text(a, V.judged(well, Http.hexlen(b),
    String.length(b)))) == False{} : Bool}
  {Next.next.size(Bool.and(Http.hex.digits(b), well), b, a,
      t => Next.next.chunks(g, t))
    == left(Line.scan.text(a, V.judged(well, Http.hexlen(b),
        String.length(b))),
      Bool.and(Bool.not(Run.odd.of(Run.chars(b, Line.scan.start()))),
        Line.scan.unmarked(a, V.judged(well, Http.hexlen(b),
          String.length(b)))),
      String.drop(a, Line.scan.walked(a, V.judged(well, Http.hexlen(b),
        String.length(b))))) : Maybe<&2, String>}

def well.next(b, a, g, el, ih, well, ew, en):
  match well:
    case False{}:
      %Equal.sym(Bool, Bool.and(Http.hex.digits(b), False{}), False{},
        Split.and.false(Http.hex.digits(b)))
        : {Next.next.size(_, b, a, t => Next.next.chunks(g, t))
          == left(Line.scan.text(a, Line.BadSize{}),
            Bool.and(Bool.not(Run.odd.of(Run.chars(b, Line.scan.start()))),
              Line.scan.unmarked(a, Line.BadSize{})),
            String.drop(a, Line.scan.walked(a, Line.BadSize{})))
          : Maybe<&2, String>}
      %Equal.sym(Line.Scan, Line.scan.text(a, Line.BadSize{}), Line.BadSize{},
        T.stuck.bad(a))
        : {None{} == left(_,
            Bool.and(Bool.not(Run.odd.of(Run.chars(b, Line.scan.start()))),
              Line.scan.unmarked(a, Line.BadSize{})),
            String.drop(a, Line.scan.walked(a, Line.BadSize{})))
          : Maybe<&2, String>}
      {==}
    case True{}:
      +n = Http.hexlen(b)
      +s = V.sized(Nat.is_eq(n, 0n), n, String.length(b))
      +yes = {Equal.sym(Bool, True{}, Http.hex.well(Http.chunks.token(b)), ew)
        : {Http.hex.well(Http.chunks.token(b)) == True{} : Bool}}
      +all = Size.all(b)
      %Equal.sym(Bool, Bool.and(Http.hex.digits(b), True{}), all,
        Equal.trans(Bool, Bool.and(Http.hex.digits(b), True{}),
          Http.hex.digits(b), all, and.true(Http.hex.digits(b)),
          plain.all(b, yes)))
        : {Next.next.size(_, b, a, t => Next.next.chunks(g, t))
          == left(Line.scan.text(a, s),
            Bool.and(Bool.not(Run.odd.of(Run.chars(b, Line.scan.start()))),
              Line.scan.unmarked(a, s)),
            String.drop(a, Line.scan.walked(a, s))) : Maybe<&2, String>}
      %Equal.sym(Bool, Run.odd.of(Run.chars(b, Line.scan.start())),
        Bool.not(all), odd(b, yes))
        : {Next.next.size(all, b, a, t => Next.next.chunks(g, t))
          == left(Line.scan.text(a, s),
            Bool.and(Bool.not(_), Line.scan.unmarked(a, s)),
            String.drop(a, Line.scan.walked(a, s))) : Maybe<&2, String>}
      %Equal.sym(Bool, Bool.not(Bool.not(all)), all, not.not(all))
        : {Next.next.size(all, b, a, t => Next.next.chunks(g, t))
          == left(Line.scan.text(a, s),
            Bool.and(_, Line.scan.unmarked(a, s)),
            String.drop(a, Line.scan.walked(a, s))) : Maybe<&2, String>}
      clean.next(b, a, g, el, ih, all, en)

law over.next:
  for +b: String
  for +a: String
  for +g: Nat
  for +el: {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}
  for ih: Walk(g)
  for past: Bool
  for +en: {O.long(Line.scan.text(a, V.held(past,
    V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
      String.length(b))))) == False{} : Bool}
  {Next.next.size(Next.next.plain(b), b, a, t => Next.next.chunks(g, t))
    == left(Line.scan.text(a, V.held(past,
        V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
          String.length(b)))),
      Bool.and(Bool.not(Run.odd.of(Run.chars(b, Line.scan.start()))),
        Line.scan.unmarked(a, V.held(past,
          V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
            String.length(b))))),
      String.drop(a, Line.scan.walked(a, V.held(past,
        V.judged(Http.hex.well(Http.chunks.token(b)), Http.hexlen(b),
          String.length(b)))))) : Maybe<&2, String>}

def over.next(b, a, g, el, ih, past, en):
  match past:
    case True{}:
      M1.eq.bit.absurd(&2, {Next.next.size(Next.next.plain(b), b, a,
          t => Next.next.chunks(g, t))
        == left(Line.scan.text(a, Line.Long{}),
          Bool.and(Bool.not(Run.odd.of(Run.chars(b, Line.scan.start()))),
            Line.scan.unmarked(a, Line.Long{})),
          String.drop(a, Line.scan.walked(a, Line.Long{})))
        : Maybe<&2, String>},
        Equal.trans(Bool, False{}, O.long(Line.scan.text(a, Line.Long{})),
          True{}, Equal.sym(Bool, O.long(Line.scan.text(a, Line.Long{})),
            False{}, en),
          Equal.cong(Line.Scan, Bool, v => O.long(v),
            Line.scan.text(a, Line.Long{}), Line.Long{}, T.stuck.long(a))))
    case False{}:
      well.next(b, a, g, el, ih, Http.hex.well(Http.chunks.token(b)), {==},
        en)

# a state that is not Long was not on the way
law short.of:
  for +s: Line.Scan
  for +a: String
  for +e: {O.long(Line.scan.text(a, s)) == False{} : Bool}
  {O.long(s) == False{} : Bool}

def short.of(s, a, e):
  Whole.short(s, a, Line.scan.text(a, s), {==}, e, O.long(s), {==})

law cut.next:
  for c: Http.Cut
  for +s: String
  for +g: Nat
  for +ec: {c == Http.divide(s, "\r\n") : Http.Cut}
  for +el: {Nat.is_lt(String.length(s), 2n+g) == True{} : Bool}
  for +en: {O.long(R.state(s)) == False{} : Bool}
  for ih: Walk(g)
  {Next.next.sized(c, t => Next.next.chunks(g, t))
    == left(R.state(s), unmarked(s), String.drop(s, walked(s)))
    : Maybe<&2, String>}

def cut.next(c, s, g, ec, el, en, ih):
  match c:
    case Http.NoCut{}:
      +ep = {Lines.plain.of(Http.NoCut{}, s, ec)
        : {Run.plain(s) == True{} : Bool}}
      left.short(R.state(s), unmarked(s), String.drop(s, walked(s)),
        R.line.short(R.state(s), O.line(s, R.start(), {==}, ep), en))
    case Http.Cut{+b, +a}:
      +ep = {Lines.plain.of(Http.Cut{b, a}, s, ec)
        : {Run.plain(b) == True{} : Bool}}
      +es = {Cut.whole(s, "\r\n", b, a, ec) : {Whole.lf(b, a) == s : String}}
      +el2 = {Equal.trans(Bool,
        Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g),
        Nat.is_lt(String.length(s), 2n+g), True{},
        Equal.cong(String, Bool, v => Nat.is_lt(String.length(v), 2n+g),
          Whole.lf(b, a), s, es), el)
        : {Nat.is_lt(String.length(Whole.lf(b, a)), 2n+g) == True{} : Bool}}
      +v = V.verdict(b)
      +f = Whole.left(b)
      +ef = {V.line(b) : {f == v : Line.Scan}}
      +back = {Equal.sym(String, Whole.lf(b, a), s, es)
        : {s == Whole.lf(b, a) : String}}
      +et = {Equal.trans(Line.Scan, R.state(s), R.state(Whole.lf(b, a)),
        Line.scan.text(a, v),
        Equal.cong(String, Line.Scan, x => R.state(x), s, Whole.lf(b, a),
          back), Lines.after(b, a, ep))
        : {R.state(s) == Line.scan.text(a, v) : Line.Scan}}
      +ev = {Equal.trans(Bool, O.long(Line.scan.text(a, v)),
        O.long(R.state(s)), False{},
        Equal.cong(Line.Scan, Bool, x => O.long(x), Line.scan.text(a, v),
          R.state(s), Equal.sym(Line.Scan, R.state(s), Line.scan.text(a, v),
            et)), en) : {O.long(Line.scan.text(a, v)) == False{} : Bool}}
      +lf = {Equal.trans(Bool, O.long(f), O.long(v), False{},
        Equal.cong(Line.Scan, Bool, x => O.long(x), f, v, ef),
        short.of(v, a, ev)) : {O.long(f) == False{} : Bool}}
      +odd = Bool.not(Run.odd.of(Run.chars(b, Line.scan.start())))
      +eu = {Equal.trans(Bool, unmarked(s), unmarked(Whole.lf(b, a)),
        Bool.and(odd, Line.scan.unmarked(a, v)),
        Equal.cong(String, Bool, x => unmarked(x), s, Whole.lf(b, a), back),
        Equal.trans(Bool, unmarked(Whole.lf(b, a)),
          Bool.and(odd, Line.scan.unmarked(a, f)),
          Bool.and(odd, Line.scan.unmarked(a, v)),
          Whole.unmarked(b, a, ep, lf),
          Equal.cong(Line.Scan, Bool,
            x => Bool.and(odd, Line.scan.unmarked(a, x)), f, v, ef)))
        : {unmarked(s) == Bool.and(odd, Line.scan.unmarked(a, v)) : Bool}}
      +z = Line.scan.octet(Line.scan.octet(Line.scan.text(b, Line.scan.start()),
        '\r'), '\n')
      +ez = {Equal.trans(Line.Scan, z, f, v, Whole.by.cr(b, "", ep), ef)
        : {z == v : Line.Scan}}
      +w = Line.scan.walked(a, v)
      +ed = {Equal.trans(Nat, walked(s), walked(Whole.lf(b, a)),
        Nat.add(String.length(b), 2n+w),
        Equal.cong(String, Nat, x => walked(x), s, Whole.lf(b, a), back),
        Equal.trans(Nat, walked(Whole.lf(b, a)),
          Nat.add(String.length(b), 2n+Line.scan.walked(a, z)),
          Nat.add(String.length(b), 2n+w), Whole.walked(b, a, ep, lf),
          Equal.cong(Line.Scan, Nat,
            x => Nat.add(String.length(b), 2n+Line.scan.walked(a, x)), z, v,
            ez)))
        : {walked(s) == Nat.add(String.length(b), 2n+w) : Nat}}
      +drop = {Equal.trans(String, String.drop(s, walked(s)),
        String.drop(Whole.lf(b, a), Nat.add(String.length(b), 2n+w)),
        String.drop(a, w),
        Equal.trans(String, String.drop(s, walked(s)),
          String.drop(Whole.lf(b, a), walked(s)),
          String.drop(Whole.lf(b, a), Nat.add(String.length(b), 2n+w)),
          Equal.cong(String, String, x => String.drop(x, walked(s)), s,
            Whole.lf(b, a), back),
          Equal.cong(Nat, String, x => String.drop(Whole.lf(b, a), x),
            walked(s), Nat.add(String.length(b), 2n+w), ed)),
        drop.app(b, SCon{'\r', SCon{'\n', a}}, 2n+w))
        : {String.drop(s, walked(s)) == String.drop(a, w) : String}}
      %Equal.sym(Line.Scan, R.state(s), Line.scan.text(a, v), et)
        : {Next.next.size(Next.next.plain(b), b, a,
            x => Next.next.chunks(g, x))
          == left(_, unmarked(s), String.drop(s, walked(s)))
          : Maybe<&2, String>}
      %Equal.sym(Bool, unmarked(s), Bool.and(odd, Line.scan.unmarked(a, v)),
        eu)
        : {Next.next.size(Next.next.plain(b), b, a,
            x => Next.next.chunks(g, x))
          == left(Line.scan.text(a, v), _, String.drop(s, walked(s)))
          : Maybe<&2, String>}
      %Equal.sym(String, String.drop(s, walked(s)), String.drop(a, w), drop)
        : {Next.next.size(Next.next.plain(b), b, a,
            x => Next.next.chunks(g, x))
          == left(Line.scan.text(a, v),
            Bool.and(odd, Line.scan.unmarked(a, v)), _) : Maybe<&2, String>}
      over.next(b, a, g, el2, ih, Nat.is_lt(65534n, String.length(b)), ev)

# LAW: what today leaves after a chunked body
law next:
  for f: Nat
  Walk(f)

def next(f):
  match f:
    case 0n:
      +s => +e => +_el => M1.eq.bit.absurd(&2,
        {Next.next.chunks(0n, s)
          == left(R.state(s), unmarked(s), String.drop(s, walked(s)))
          : Maybe<&2, String>},
        Equal.trans(Bool, False{}, Nat.is_lt(String.length(s), 0n), True{},
          Equal.sym(Bool, Nat.is_lt(String.length(s), 0n), False{},
            D.below(String.length(s))), e))
    case 1n+ +g:
      +s => +e => +el => cut.next(Http.divide(s, "\r\n"), s, g, {==},
        Shorter.weaken(String.length(s), 1n+g, e), el, next(g))
