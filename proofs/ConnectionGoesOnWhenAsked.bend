# proofs of laws/ConnectionGoesOnWhenAsked.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../laws/ConnectionGoesOnWhenAsked.bend as Laws
import ./lemmas/ChunksSettled.bend as Settled
import ./lemmas/WalksOverAppendedText.bend as W

law and_true:
  for x: Bool
  {Bool.and(x, True{}) == x : Bool}

def and_true(x):
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.asked_now(options):
  and_true(Bool.not(Next.next.option(options, "close")))

def Laws.asked_old(options):
  {==}

def Laws.asked_other(version, options, e, f):
  %e : {Bool.and(Bool.not(Next.next.option(options, "close")),
    Bool.or(_, Bool.and(String.eq(version, "HTTP/1.0"),
      Next.next.option(options, "keep-alive")))) == False{} : Bool}
  %f : {Bool.and(Bool.not(Next.next.option(options, "close")),
    Bool.or(False{}, Bool.and(_, Next.next.option(options, "keep-alive"))))
    == False{} : Bool}
  Settled.and_false(Bool.not(Next.next.option(options, "close")))

def Laws.unasked_ends(before, ls, after, e):
  %e : {Next.next.when(Bool.and(_, Next.next.clear(before)),
    String.eq(Http.version.of(Http.first(ls)), "HTTP/1.0"),
    _u => Next.next.left(
      Http.head.values(Http.head.rest(ls), "transfer-encoding"),
      Http.head.values(Http.head.rest(ls), "content-length"), Next.next.most(),
      after))
    == Next.Ends{} : Next.Next}
  {==}

# --- options ---

def Laws.option_found(before, v, after, name, e):
  match before:
    case []:
      %e : {Bool.or(_, Next.next.option(after, name)) == True{} : Bool}
      {==}
    case +h <> +t:
      +more = List.append(&2, String, t, v <> after)
      +own = Next.next.item(String.split(h, ','), name)
      Equal.trans(Bool, Bool.or(own, Next.next.option(more, name)),
        Bool.or(own, True{}), True{},
        Equal.cong(Bool, Bool, x => Bool.or(own, x),
          Next.next.option(more, name), True{},
          Laws.option_found(t, v, after, name, e)), W.or_true(own))

def Laws.item_found(before, item, after, name, e):
  match before:
    case []:
      %e : {Bool.or(_, Next.next.item(after, name)) == True{} : Bool}
      {==}
    case +h <> +t:
      +more = List.append(&2, String, t, item <> after)
      +own = String.eq(String.to_lower(Http.blanks.trim(h)), name)
      Equal.trans(Bool, Bool.or(own, Next.next.item(more, name)),
        Bool.or(own, True{}), True{},
        Equal.cong(Bool, Bool, x => Bool.or(own, x), Next.next.item(more, name),
          True{}, Laws.item_found(t, item, after, name, e)), W.or_true(own))

def Laws.option_adds(v, vs, name):
  {==}

def Laws.item_adds(item, items, name):
  {==}
