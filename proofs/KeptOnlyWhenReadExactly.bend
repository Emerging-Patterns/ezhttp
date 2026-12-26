# proofs of laws/KeptOnlyWhenReadExactly.bend
import Base
import ../src/http.bend as Http
import ../src/keep.bend as Keep
import ../laws/KeptOnlyWhenReadExactly.bend as Laws
import ./lemmas/CorsBool.bend as Bools
import ./lemmas/EqualMeansOne.bend as One

def Laws.kept_planned(_asked, ls, n, hs, f, after, e):
  %e : {Bool.and(Keep.keep.head(ls), Keep.keep.plan(_, after))
    == Bool.and(Keep.keep.head(ls),
      Bool.and(U32.is_ge(n, 200), Keep.keep.exact(f, after))) : Bool}
  {==}

def Laws.kept_torn(_asked, ls, _why, after, e):
  %e : {Bool.and(Keep.keep.head(ls), Keep.keep.plan(_, after)) == False{} : Bool}
  Bools.and_false(Keep.keep.head(ls))

def Laws.head_version(ls, e):
  %e : {Bool.and(_, Bool.not(Keep.keep.closes(Http.head.values(ls, "connection"))))
    == False{} : Bool}
  {==}

# LAW: a test that holds makes any `or` it is second in hold
law or_true:
  for b: Bool
  {Bool.or(b, True{}) == True{} : Bool}

def or_true(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a `close` is found wherever it stands among a head's Connection values
law closes_any:
  for +a: List<&2, String>
  for +v: String
  for +b: List<&2, String>
  for +c: {String.contains(String.to_lower(v), "close") == True{} : Bool}
  {Keep.keep.closes(List.append(&2, String, a, v <> b)) == True{} : Bool}

def closes_any(a, v, b, c):
  match a:
    case []:
      %Equal.sym(Bool, String.contains(String.to_lower(v), "close"), True{}, c)
        : {Bool.or(_, Keep.keep.closes(b)) == True{} : Bool}
      {==}
    case +h <> +t:
      %Equal.sym(Bool, Keep.keep.closes(List.append(&2, String, t, v <> b)),
        True{}, closes_any(t, v, b, c))
        : {Bool.or(String.contains(String.to_lower(h), "close"), _) == True{} : Bool}
      or_true(String.contains(String.to_lower(h), "close"))

def Laws.head_close(ls, a, v, b, e, c):
  %Equal.sym(List<&2, String>, Http.head.values(ls, "connection"),
    List.append(&2, String, a, v <> b), e)
    : {Bool.and(String.starts_with(Http.first(ls), "HTTP/1.1 "),
      Bool.not(Keep.keep.closes(_))) == False{} : Bool}
  %Equal.sym(Bool, Keep.keep.closes(List.append(&2, String, a, v <> b)), True{},
    closes_any(a, v, b, c))
    : {Bool.and(String.starts_with(Http.first(ls), "HTTP/1.1 "), Bool.not(_))
      == False{} : Bool}
  Bools.and_false(String.starts_with(Http.first(ls), "HTTP/1.1 "))

def Laws.exact_sized_only(n, after, e):
  One.nat_eq_true(after, n, e)

def Laws.exact_sized(n):
  One.nat_eq_self(n)

def Laws.exact_bare_only(after, e):
  One.nat_eq_true(after, 0n, e)

def Laws.exact_chunked(_after):
  {==}

def Laws.exact_closed(_after):
  {==}
