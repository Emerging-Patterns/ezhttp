# the machine over a trailer section: it finishes where the first CR LF CR LF
# does, and is Long where the section or what has arrived of it is
import Base
import ../../src/http.bend as Http
import ../../src/chunkline.bend as Line
import ./BaseEqualities.bend as M1
import ./NatOrder.bend as M3
import ./NumberOrder.bend as Num
import ./EqualMeansOne.bend as One

law stuck.done:
  for t: String
  for +clean: Bool
  {Line.scan.text(t, Line.Finished{clean}) == Line.Finished{clean} : Line.Scan}

def stuck.done(t, clean):
  match t:
    case SNil{}:
      {==}
    case SCon{_c, rest}:
      stuck.done(rest, clean)

law stuck.long:
  for t: String
  {Line.scan.text(t, Line.Long{}) == Line.Long{} : Line.Scan}

def stuck.long(t):
  match t:
    case SNil{}:
      {==}
    case SCon{_c, rest}:
      stuck.long(rest)

law stuck.bad:
  for t: String
  {Line.scan.text(t, Line.BadSize{}) == Line.BadSize{} : Line.Scan}

def stuck.bad(t):
  match t:
    case SNil{}:
      {==}
    case SCon{_c, rest}:
      stuck.bad(rest)

# --- where the section ends ---

# one more than the place found
def later(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{j}:
      Some{1n+j}

def more(k: Nat, m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{j}:
      Some{Nat.add(k, j)}

def ends.on(done: Bool, rest: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match done:
    case True{}:
      Some{0n}
    case False{}:
      later(rest(Unit{}))

# the matched octets after one more
def after(+k: Nat, +c: Char) -> Nat:
  Line.scan.next(Char.is_eq(c, Line.scan.want(k)), k, c)

# the place of the octet that ends the section, `k` octets of the CR LF CR LF
# matched before the text
def ends(t: String, +k: Nat) -> Maybe<&2, Nat>:
  match t:
    case SNil{}:
      None{}
    case SCon{+c, rest}:
      +next = after(k, c)
      ends.on(Nat.is_eq(next, 4n), _u => ends(rest, next))

# the matched octets after all of a text
def last(t: String, k: Nat) -> Nat:
  match t:
    case SNil{}:
      k
    case SCon{c, rest}:
      last(rest, after(k, c))

# --- the machine ---

def finished(over: Bool, clean: Bool) -> Line.Scan:
  match over:
    case True{}:
      Line.Long{}
    case False{}:
      Line.Finished{clean}

def going(long: Bool, k: Nat, total: Nat, run: Nat) -> Line.Scan:
  match long:
    case True{}:
      Line.Long{}
    case False{}:
      Line.Trail{k, total, run}

# the state the text of a section says: finished at the octet found, else
# still in it, either way Long past the limit
def said(
  m: Maybe<&2, Nat>,
  k: Nat,
  +total: Nat,
  +run: Nat,
  +len: Nat
) -> Line.Scan:
  match m:
    case Some{+j}:
      finished(Nat.is_lt(65536n, Nat.add(1n+total, j)),
        Nat.is_eq(Nat.add(run, j), 1n))
    case None{}:
      going(Nat.is_le(65536n, Nat.add(total, len)), k, Nat.add(total, len),
        Nat.add(run, len))

law over_le:
  for k: Nat
  for +n: Nat
  for +j: Nat
  for e: {Nat.is_le(k, n) == True{} : Bool}
  {Nat.is_le(k, Nat.add(n, j)) == True{} : Bool}

def over_le(k, n, j, e):
  match k n:
    case 0n _:
      Num.le_zero(Nat.add(n, j))
    case 1n+p 0n:
      M1.eq.bit.absurd(&2, {Nat.is_le(1n+p, j) == True{} : Bool}, e)
    case 1n+p 1n+q:
      over_le(p, q, j, e)

law lt_of_le:
  for k: Nat
  for n: Nat
  for e: {Nat.is_le(k, n) == True{} : Bool}
  {Nat.is_lt(k, 1n+n) == True{} : Bool}

def lt_of_le(k, n, e):
  match k n:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      M1.eq.bit.absurd(&2, {Nat.is_lt(1n+p, 1n) == True{} : Bool}, e)
    case 1n+p 1n+q:
      lt_of_le(p, q, e)

# the same answer counted from one octet on
law said.step:
  for m: Maybe<&2, Nat>
  for +k: Nat
  for +total: Nat
  for +run: Nat
  for +len: Nat
  {said(m, k, 1n+total, 1n+run, len) == said(later(m), k, total, run, 1n+len)
    : Line.Scan}

def said.step(m, k, total, run, len):
  match m:
    case Some{+j}:
      %Equal.sym(Nat, Nat.add(total, 1n+j), 1n+Nat.add(total, j),
        M3.add_succ(total, j))
        : {finished(Nat.is_lt(65536n, 2n+Nat.add(total, j)),
          Nat.is_eq(1n+Nat.add(run, j), 1n))
          == finished(Nat.is_lt(65536n, 1n+_),
            Nat.is_eq(Nat.add(run, 1n+j), 1n)) : Line.Scan}
      %Equal.sym(Nat, Nat.add(run, 1n+j), 1n+Nat.add(run, j),
        M3.add_succ(run, j))
        : {finished(Nat.is_lt(65536n, 2n+Nat.add(total, j)),
          Nat.is_eq(1n+Nat.add(run, j), 1n))
          == finished(Nat.is_lt(65536n, 2n+Nat.add(total, j)),
            Nat.is_eq(_, 1n)) : Line.Scan}
      {==}
    case None{}:
      %Equal.sym(Nat, Nat.add(total, 1n+len), 1n+Nat.add(total, len),
        M3.add_succ(total, len))
        : {going(Nat.is_le(65536n, 1n+Nat.add(total, len)), k,
          1n+Nat.add(total, len), 1n+Nat.add(run, len))
          == going(Nat.is_le(65536n, _), k, _, Nat.add(run, 1n+len))
          : Line.Scan}
      %Equal.sym(Nat, Nat.add(run, 1n+len), 1n+Nat.add(run, len),
        M3.add_succ(run, len))
        : {going(Nat.is_le(65536n, 1n+Nat.add(total, len)), k,
          1n+Nat.add(total, len), 1n+Nat.add(run, len))
          == going(Nat.is_le(65536n, 1n+Nat.add(total, len)), k,
            1n+Nat.add(total, len), _) : Line.Scan}
      {==}

# past the limit with the octet just taken
law said.on:
  for m: Maybe<&2, Nat>
  for +k: Nat
  for +total: Nat
  for +run: Nat
  for +len: Nat
  for e: {Nat.is_le(65536n, 1n+total) == True{} : Bool}
  {Line.Long{} == said(later(m), k, total, run, 1n+len) : Line.Scan}

def said.on(m, k, total, run, len, e):
  match m:
    case Some{+j}:
      %Equal.sym(Bool, Nat.is_lt(65536n, Nat.add(1n+total, 1n+j)), True{},
        lt_of_le(65536n, Nat.add(total, 1n+j),
          Equal.trans(Bool, Nat.is_le(65536n, Nat.add(total, 1n+j)),
            Nat.is_le(65536n, Nat.add(1n+total, j)), True{},
            Equal.cong(Nat, Bool, x => Nat.is_le(65536n, x),
              Nat.add(total, 1n+j), 1n+Nat.add(total, j),
              M3.add_succ(total, j)),
            over_le(65536n, 1n+total, j, e))))
        : {Line.Long{} == finished(_, Nat.is_eq(Nat.add(run, 1n+j), 1n))
          : Line.Scan}
      {==}
    case None{}:
      %Equal.sym(Bool, Nat.is_le(65536n, Nat.add(total, 1n+len)), True{},
        Equal.trans(Bool, Nat.is_le(65536n, Nat.add(total, 1n+len)),
          Nat.is_le(65536n, Nat.add(1n+total, len)), True{},
          Equal.cong(Nat, Bool, x => Nat.is_le(65536n, x),
            Nat.add(total, 1n+len), 1n+Nat.add(total, len),
            M3.add_succ(total, len)),
          over_le(65536n, 1n+total, len, e)))
        : {Line.Long{} == going(_, k, Nat.add(total, 1n+len),
          Nat.add(run, 1n+len)) : Line.Scan}
      {==}

law run:
  for t: String
  for +k: Nat
  for +total: Nat
  for +sofar: Nat
  for +e: {False{} == Nat.is_le(65536n, total) : Bool}
  {Line.scan.text(t, Line.Trail{k, total, sofar})
    == said(ends(t, k), last(t, k), total, sofar, String.length(t)) : Line.Scan}

law run.done:
  for +t: String
  for +total: Nat
  for +run: Nat
  for +k: Nat
  for over: Bool
  {Line.scan.text(t, Line.scan.within(over, Line.Finished{Nat.is_eq(run, 1n)}))
    == finished(over, Nat.is_eq(run, 1n)) : Line.Scan}

def run.done(t, total, run, k, over):
  match over:
    case True{}:
      stuck.long(t)
    case False{}:
      stuck.done(t, Nat.is_eq(run, 1n))

law run.on:
  for +t: String
  for +next: Nat
  for +total: Nat
  for +r: Nat
  for long: Bool
  for +el: {long == Nat.is_le(65536n, 1n+total) : Bool}
  for ih: @+e: {False{} == Nat.is_le(65536n, 1n+total) : Bool} ->
    {Line.scan.text(t, Line.Trail{next, 1n+total, 1n+r})
      == said(ends(t, next), last(t, next), 1n+total, 1n+r, String.length(t))
      : Line.Scan}
  {Line.scan.text(t, Line.scan.going(long, next, 1n+total, 1n+r))
    == said(later(ends(t, next)), last(t, next), total, r,
      1n+String.length(t)) : Line.Scan}

def run.on(t, next, total, r, long, el, ih):
  match long:
    case True{}:
      %Equal.sym(Line.Scan, Line.scan.text(t, Line.Long{}), Line.Long{},
        stuck.long(t))
        : {_ == said(later(ends(t, next)), last(t, next), total, r,
          1n+String.length(t)) : Line.Scan}
      said.on(ends(t, next), last(t, next), total, r, String.length(t),
        Equal.sym(Bool, True{}, Nat.is_le(65536n, 1n+total), el))

    case False{}:
      Equal.trans(Line.Scan, Line.scan.text(t, Line.Trail{next, 1n+total,
          1n+r}),
        said(ends(t, next), last(t, next), 1n+total, 1n+r, String.length(t)),
        said(later(ends(t, next)), last(t, next), total, r,
          1n+String.length(t)),
        ih(el), said.step(ends(t, next), last(t, next), total, r,
          String.length(t)))

law run.octet:
  for done: Bool
  for +t: String
  for +next: Nat
  for +total: Nat
  for +r: Nat
  for +ed: {done == Nat.is_eq(next, 4n) : Bool}
  for +e: {False{} == Nat.is_le(65536n, total) : Bool}
  for ih: @+e: {False{} == Nat.is_le(65536n, 1n+total) : Bool} ->
    {Line.scan.text(t, Line.Trail{next, 1n+total, 1n+r})
      == said(ends(t, next), last(t, next), 1n+total, 1n+r, String.length(t))
      : Line.Scan}
  {Line.scan.text(t, Line.scan.done(done, next, 1n+total, r))
    == said(ends.on(done, _u => ends(t, next)), last(t, next), total, r,
      1n+String.length(t)) : Line.Scan}

def run.octet(done, t, next, total, r, ed, e, ih):
  match done:
    case True{}:
      %Equal.sym(Nat, Nat.add(total, 0n), total, M3.add_zero(total))
        : {Line.scan.text(t, Line.scan.within(Nat.is_lt(65536n, 1n+total),
          Line.Finished{Nat.is_eq(r, 1n)}))
          == finished(Nat.is_lt(65536n, 1n+_), Nat.is_eq(Nat.add(r, 0n), 1n))
          : Line.Scan}
      %Equal.sym(Nat, Nat.add(r, 0n), r, M3.add_zero(r))
        : {Line.scan.text(t, Line.scan.within(Nat.is_lt(65536n, 1n+total),
          Line.Finished{Nat.is_eq(r, 1n)}))
          == finished(Nat.is_lt(65536n, 1n+total), Nat.is_eq(_, 1n))
          : Line.Scan}
      run.done(t, total, r, next, Nat.is_lt(65536n, 1n+total))
    case False{}:
      run.on(t, next, total, r, Nat.is_le(65536n, 1n+total), {==}, ih)

def run(t, k, total, sofar, e):
  match t:
    case SNil{}:
      %Equal.sym(Nat, Nat.add(total, 0n), total, M3.add_zero(total))
        : {Line.Trail{k, total, sofar}
          == going(Nat.is_le(65536n, _), k, _, Nat.add(sofar, 0n)) : Line.Scan}
      %Equal.sym(Nat, Nat.add(sofar, 0n), sofar, M3.add_zero(sofar))
        : {Line.Trail{k, total, sofar}
          == going(Nat.is_le(65536n, total), k, total, _) : Line.Scan}
      %e : {Line.Trail{k, total, sofar} == going(_, k, total, sofar)
        : Line.Scan}
      {==}
    case SCon{+c, +rest}:
      +next = after(k, c)
      run.octet(Nat.is_eq(next, 4n), rest, next, total, sofar, {==}, e,
        +e2 => run(rest, next, 1n+total, 1n+sofar, e2))
