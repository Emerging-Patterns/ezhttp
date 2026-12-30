# proofs of laws/ReplyEndsWhereItSays.bend
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../laws/ReplyEndsWhereItSays.bend as Laws
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/ChunksSettled.bend as Settled
import ./lemmas/WalksOverAppendedText.bend as W

# --- which replies end the connection ---

law unless_same:
  for ends: Bool
  for n: Next.Next
  for e: {True{} == Next.next.on(Next.next.unless(ends, n)) : Bool}
  {Next.next.unless(ends, n) == n : Next.Next}

def unless_same(ends, n, e):
  match ends:
    case True{}:
      M1.eq.bit.absurd(&2, {Next.Ends{} == n : Next.Next},
        Equal.sym(Bool, True{}, False{}, e))
    case False{}:
      {==}

def Laws.reply_same(n, bare, stream, status, hs, e):
  match n:
    case Next.Ends{}:
      {==}
    case Next.Goes{+old, +left}:
      unless_same(Bool.or(Bool.not(Next.next.final(status)),
        Bool.or(Next.next.option(Next.next.values(hs, "connection"), "close"),
          Bool.not(Next.next.ended(bare, Bool.and(stream, old), hs)))),
        Next.Goes{old, left}, e)

def Laws.reply_goes(n, bare, status, e):
  match n:
    case Next.Ends{}:
      {==}
    case Next.Goes{+old, +left}:
      match bare:
        case True{}:
          %e : {Next.next.unless(Bool.or(Bool.not(_), False{}),
            Next.Goes{old, left}) == Next.Goes{old, left} : Next.Next}
          {==}
        case False{}:
          %e : {Next.next.unless(Bool.or(Bool.not(_), False{}),
            Next.Goes{old, left}) == Next.Goes{old, left} : Next.Next}
          {==}

def Laws.reply_closes(n, bare, stream, status, hs, e):
  match n:
    case Next.Ends{}:
      {==}
    case Next.Goes{+old, +left}:
      +early = Bool.not(Next.next.final(status))
      %e : {Next.next.unless(Bool.or(early, Bool.or(_,
        Bool.not(Next.next.ended(bare, Bool.and(stream, old), hs)))),
        Next.Goes{old, left}) == Next.Ends{} : Next.Next}
      Equal.cong(Bool, Next.Next, x => Next.next.unless(x,
        Next.Goes{old, left}), Bool.or(early, True{}), True{}, W.or_true(early))

# a reply after which the client can't tell what comes ends the connection
law lost_ends:
  for +early: Bool
  for +told: Bool
  for +n: Next.Next
  {Next.next.unless(Bool.or(early, Bool.or(told, True{})), n) == Next.Ends{}
    : Next.Next}

def lost_ends(early, told, n):
  Equal.trans(Next.Next,
    Next.next.unless(Bool.or(early, Bool.or(told, True{})), n),
    Next.next.unless(Bool.or(early, True{}), n), Next.Ends{},
    Equal.cong(Bool, Next.Next, x => Next.next.unless(Bool.or(early, x), n),
      Bool.or(told, True{}), True{}, W.or_true(told)),
    Equal.cong(Bool, Next.Next, x => Next.next.unless(x, n),
      Bool.or(early, True{}), True{}, W.or_true(early)))

def Laws.reply_says(n, stream, status, hs, e):
  match n:
    case Next.Ends{}:
      {==}
    case Next.Goes{+old, +left}:
      +early = Bool.not(Next.next.final(status))
      +told = Next.next.option(Next.next.values(hs, "connection"), "close")
      +new = Bool.not(Bool.and(stream, old))
      %e : {Next.next.unless(Bool.or(early, Bool.or(told,
        Bool.not(Bool.and(new, Bool.not(_))))), Next.Goes{old, left})
        == Next.Ends{} : Next.Next}
      %Equal.sym(Bool, Bool.and(new, False{}), False{}, Settled.and_false(new))
        : {Next.next.unless(Bool.or(early, Bool.or(told, Bool.not(_))),
          Next.Goes{old, left}) == Next.Ends{} : Next.Next}
      lost_ends(early, told, Next.Goes{old, left})

def Laws.reply_old(left, status, hs):
  lost_ends(Bool.not(Next.next.final(status)),
    Next.next.option(Next.next.values(hs, "connection"), "close"),
    Next.Goes{True{}, left})

def Laws.reply_interim(n, bare, stream, status, hs, e):
  match n:
    case Next.Ends{}:
      {==}
    case Next.Goes{+old, +left}:
      %e : {Next.next.unless(Bool.or(Bool.not(_),
        Bool.or(Next.next.option(Next.next.values(hs, "connection"), "close"),
          Bool.not(Next.next.ended(bare, Bool.and(stream, old), hs)))),
        Next.Goes{old, left}) == Next.Ends{} : Next.Next}
      {==}

# --- the reply's own fields ---

# a field of a reply that says something of its length
def framing(+name: String) -> Bool:
  +n = String.to_lower(Http.blanks.trim(name))
  Bool.or(String.eq(n, "content-length"), String.eq(n, "transfer-encoding"))

law says_found:
  for before: List<&2, Http.Header>
  for +name: String
  for +value: String
  for +after: List<&2, Http.Header>
  for +e: {framing(name) == True{} : Bool}
  {Next.next.says(List.append(&2, Http.Header, before,
    Http.H{name, value} <> after)) == True{} : Bool}

def says_found(before, name, value, after, e):
  match before:
    case []:
      Equal.cong(Bool, Bool, x => Bool.or(x, Next.next.says(after)),
        framing(name), True{}, e)
    case Http.H{+n, +v} <> +t:
      +more = List.append(&2, Http.Header, t, Http.H{name, value} <> after)
      Equal.trans(Bool, Bool.or(framing(n), Next.next.says(more)),
        Bool.or(framing(n), True{}), True{},
        Equal.cong(Bool, Bool, x => Bool.or(framing(n), x),
          Next.next.says(more), True{}, says_found(t, name, value, after, e)),
        W.or_true(framing(n)))

def Laws.says_length(before, name, value, after, e):
  +n = String.to_lower(Http.blanks.trim(name))
  says_found(before, name, value, after, Equal.cong(Bool, Bool,
    x => Bool.or(x, String.eq(n, "transfer-encoding")),
    String.eq(n, "content-length"), True{},
    Equal.sym(Bool, True{}, String.eq(n, "content-length"), e)))

def Laws.says_coding(before, name, value, after, e):
  +n = String.to_lower(Http.blanks.trim(name))
  +sized = String.eq(n, "content-length")
  says_found(before, name, value, after, Equal.trans(Bool,
    Bool.or(sized, String.eq(n, "transfer-encoding")), Bool.or(sized, True{}),
    True{}, Equal.cong(Bool, Bool, x => Bool.or(sized, x),
      String.eq(n, "transfer-encoding"), True{},
      Equal.sym(Bool, True{}, String.eq(n, "transfer-encoding"), e)),
    W.or_true(sized)))

def Laws.values_found(name, value, hs, e):
  %e : {Next.next.value(_, value, Next.next.values(hs, "connection"))
    == value <> Next.next.values(hs, "connection") : List<&2, String>}
  {==}

# --- its head ---

def Laws.kept_head(status, hs, n):
  {==}

def Laws.kept_head_bare(status, hs, n):
  {==}

def Laws.kept_text(status, hs, body):
  {==}

def Laws.kept_text_bare(on, status, hs, body):
  {==}

def Laws.kept_stream(status, hs):
  {==}

law ended_text.at:
  for +head: Bool
  for none: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  {Http.respond.for(False{}, Bool.or(head, none), status, hs, body)
    == Http.respond.of.body(status, hs, Bool.pick(String, head, "", body), none)
    : String}

def ended_text.at(head, none, status, hs, body):
  match head none:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

law shaped:
  for head: Bool
  for +status: U32
  for +hs: List<&2, Http.Header>
  for +body: String
  {Http.respond.of(Http.reply.for.pick(Http.Reply{status, hs, body}, head))
    == Http.respond.of.body(status, hs, Bool.pick(String, head, "", body),
      Http.status.nocontent(status)) : String}

def shaped(head, status, hs, body):
  match head:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.ended_text(method, status, hs, body):
  +head = String.eq(method, "HEAD")
  +none = Http.status.nocontent(status)
  Equal.trans(String,
    Http.respond.for(False{}, Bool.or(head, none), status, hs, body),
    Http.respond.of.body(status, hs, Bool.pick(String, head, "", body), none),
    Http.respond.of(Http.reply.for.pick(Http.Reply{status, hs, body}, head)),
    ended_text.at(head, none, status, hs, body),
    Equal.sym(String,
      Http.respond.of(Http.reply.for.pick(Http.Reply{status, hs, body}, head)),
      Http.respond.of.body(status, hs, Bool.pick(String, head, "", body), none),
      shaped(head, status, hs, body)))

def Laws.ended_head(bare, status, hs, n):
  {==}

def Laws.ended_stream(status, hs):
  {==}
