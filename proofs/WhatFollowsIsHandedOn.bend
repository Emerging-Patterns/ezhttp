# proofs of laws/WhatFollowsIsHandedOn.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/http.bend as Http
import ../src/next.bend as Next
import ../src/step.bend as Step
import ../src/held.bend as Held
import ../laws/WhatFollowsIsHandedOn.bend as Laws
import ../laws/defs/Onward.bend as D
import ./lemmas/BaseEqualities.bend as M1

# whether nothing is waited for
def is_alone(a: Held.Ahead) -> Bool:
  match a:
    case Held.Alone{}:
      True{}
    case Held.Measured{_n}:
      False{}
    case Held.Followed{}:
      False{}

# a head with something to wait for is not one with nothing
law not_alone:
  for -P: Data
  for a: Held.Ahead
  for e: {Held.Alone{} == a : Held.Ahead}
  for h: {is_alone(a) == False{} : Bool}
  P

def not_alone(P, a, e, h):
  M1.eq.bit.absurd(&2, P, Equal.sym(Bool, True{}, False{}, Equal.trans(Bool,
    True{}, is_alone(a), False{},
    Equal.cong(Held.Ahead, Bool, x => is_alone(x), Held.Alone{}, a, e), h)))

# a length is something to wait for
law a_length:
  for n: Nat
  for fits: Bool
  {is_alone(Held.held.octets(n, fits)) == False{} : Bool}

def a_length(_n, fits):
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

# --- what is left, when it is kept ---

# what was left, with this text where there was any
def give(m: Maybe<&2, String>, left: String) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{_none}:
      Some{left}

law goes:
  for +old: Bool
  for m: Maybe<&2, String>
  for +left: String
  {Next.next.goes(old, give(m, left)) == D.next(Next.next.goes(old, m), left)
    : Next.Next}

def goes(_old, m, _left):
  match m:
    case None{}:
      {==}
    case Some{_x}:
      {==}

# a connection with `left` handed on where there was nothing
law when:
  for ok: Bool
  for +old: Bool
  for +m: Maybe<&2, String>
  for +k: Maybe<&2, String>
  for +left: String
  for e: {m == give(k, left) : Maybe<&2, String>}
  {Next.next.when(ok, old, _u => m)
    == D.next(Next.next.when(ok, old, _v => k), left) : Next.Next}

def when(ok, old, m, k, left, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, String>, m, give(k, left), e) :
        {Next.next.goes(old, _) == D.next(Next.next.goes(old, k), left)
          : Next.Next}
      goes(old, k, left)

law sized_left:
  for codings: List<&2, String>
  for lens: List<&2, String>
  for +left: String
  {Held.held.left(codings, lens, left)
    == give(Held.held.left(codings, lens, ""), left) : Maybe<&2, String>}

def sized_left(codings, lens, _left):
  match codings lens:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_v, Nil{}}:
      {==}
    case Nil{} Con{_v, Con{_w, _vs}}:
      {==}
    case Con{_c, _cs} _:
      {==}

law coded_left:
  for te: Http.Coding
  for one: Bool
  for +left: String
  {Next.next.chunked.coded(te, one, Some{left})
    == give(Next.next.chunked.coded(te, one, Some{""}), left)
    : Maybe<&2, String>}

def coded_left(te, one, _left):
  match te one:
    case Http.ByChunks{} True{}:
      {==}
    case Http.ByChunks{} False{}:
      {==}
    case Http.NoCoding{} _:
      {==}
    case Http.OtherCoding{} _:
      {==}

# nothing is left of what may not be kept
law coded_none:
  for te: Http.Coding
  for one: Bool
  for +left: String
  {Next.next.chunked.coded(te, one, None{})
    == give(Next.next.chunked.coded(te, one, None{}), left)
    : Maybe<&2, String>}

def coded_none(te, one, _left):
  match te one:
    case Http.ByChunks{} True{}:
      {==}
    case Http.ByChunks{} False{}:
      {==}
    case Http.NoCoding{} _:
      {==}
    case Http.OtherCoding{} _:
      {==}

law chunked_left:
  for codings: List<&2, String>
  for lens: List<&2, String>
  for keep: Bool
  for +left: String
  {Next.next.chunked(codings, lens, Held.held.chunk.left(keep, left))
    == give(Next.next.chunked(codings, lens, Held.held.chunk.left(keep, "")),
      left) : Maybe<&2, String>}

def chunked_left(codings, lens, keep, left):
  match codings:
    case []:
      {==}
    case +c <> cs:
      match cs lens:
        case Nil{} Nil{}:
          match keep:
            case True{}:
              coded_left(Http.coding.read([c]),
                String.eq(String.to_lower(c), "chunked"), left)
            case False{}:
              coded_none(Http.coding.read([c]),
                String.eq(String.to_lower(c), "chunked"), left)
        case Nil{} _n <> _ns:
          {==}
        case _d <> _ds _:
          {==}

# --- a head with nothing to wait for ---

# what its fields say
def framed(te: Http.Coding, +lens: List<&2, String>) -> Held.Ahead:
  Held.held.framed(Step.step.frame(te, lens))

# a request framed by its Content-Length takes none of what follows, when
# nothing is waited for
law same_length:
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for l: Http.Length
  for +after: String
  for e: {Held.Alone{} == Held.held.framed(Step.step.frame.len(l))
    : Held.Ahead}
  {Http.ask.len(method, target, headers, l, after)
    == Http.ask.len(method, target, headers, l, "") : Http.Request}

def same_length(method, target, headers, l, after, e):
  match l:
    case Http.NoLength{}:
      {==}
    case Http.BadLength{}:
      {==}
    case Http.Length{+n}:
      not_alone({Http.ask.clen(method, target, headers, n, after)
        == Http.ask.clen(method, target, headers, n, "") : Http.Request},
        Held.held.octets(n, Nat.is_lt(n, 2147483648n)), e,
        a_length(n, Nat.is_lt(n, 2147483648n)))

# nor does one that sends chunks
law same_chunks:
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for present: Bool
  for +after: String
  for e: {Held.Alone{} == Held.held.framed(Step.step.frame.clash(present))
    : Held.Ahead}
  {Http.ask.te.clash(method, target, headers, after, present)
    == Http.ask.te.clash(method, target, headers, "", present)
    : Http.Request}

def same_chunks(method, target, headers, present, after, e):
  match present:
    case True{}:
      {==}
    case False{}:
      not_alone({Http.ask.chunks(method, target, headers, after)
        == Http.ask.chunks(method, target, headers, "") : Http.Request},
        Held.Followed{}, e, {==})

# the request does not take what follows
law same_request:
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +te: Http.Coding
  for +lens: List<&2, String>
  for +after: String
  for ok: Bool
  for e: {Held.Alone{} == Held.held.framed(Step.step.frame.agree(te, lens, ok))
    : Held.Ahead}
  {Http.ask.agree(method, target, headers, te, lens, after, ok)
    == Http.ask.agree(method, target, headers, te, lens, "", ok)
    : Http.Request}

# the same, by the coding
law same_coding:
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for te: Http.Coding
  for +lens: List<&2, String>
  for +after: String
  for e: {Held.Alone{} == Held.held.framed(Step.step.frame.te(te, lens))
    : Held.Ahead}
  {Http.ask.te(method, target, headers, te, lens, after)
    == Http.ask.te(method, target, headers, te, lens, "") : Http.Request}

def same_coding(method, target, headers, te, lens, after, e):
  match te:
    case Http.OtherCoding{}:
      {==}
    case Http.ByChunks{}:
      same_chunks(method, target, headers, Http.clen.any(lens), after, e)
    case Http.NoCoding{}:
      same_length(method, target, headers, Http.clen.read(lens), after, e)

def same_request(method, target, headers, te, lens, after, ok, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      same_coding(method, target, headers, te, lens, after, e)

law same_aimed:
  for +method: String
  for aimed: Http.Aimed
  for +ls: List<&2, String>
  for +after: String
  for e: {Held.Alone{} == framed(Http.head.coding(ls),
    Http.head.values(ls, "content-length")) : Held.Ahead}
  {Http.ask.aimed(method, aimed, ls, after)
    == Http.ask.aimed(method, aimed, ls, "") : Http.Request}

def same_aimed(method, aimed, ls, after, e):
  Http.Aimed{target, headers} = aimed
  +lens = Http.head.values(ls, "content-length")
  same_request(method, target, headers, Http.head.coding(ls), lens, after,
    Http.clen.agree(lens), e)

law same_origin:
  for +method: String
  for +target: String
  for +ls: List<&2, String>
  for +after: String
  for ok: Bool
  for e: {Held.Alone{} == framed(Http.head.coding(ls),
    Http.head.values(ls, "content-length")) : Held.Ahead}
  {Http.ask.origin(method, target, ls, after, ok)
    == Http.ask.origin(method, target, ls, "", ok) : Http.Request}

def same_origin(method, target, ls, after, ok, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      same_aimed(method, Http.target.taken(Http.target.origin(target), method,
        target, Http.head.list(ls)), ls, after, e)

law same_parts:
  for ps: List<&2, String>
  for +ls: List<&2, String>
  for +after: String
  for e: {Held.Alone{} == framed(Http.head.coding(ls),
    Http.head.values(ls, "content-length")) : Held.Ahead}
  {Http.ask.parts(ps, ls, after) == Http.ask.parts(ps, ls, "") : Http.Request}

def same_parts(ps, ls, after, e):
  match ps:
    case []:
      {==}
    case +m <> rest:
      match rest:
        case []:
          {==}
        case +t <> _version:
          same_origin(m, t, ls, after,
            Http.target.form(m, t, Http.target.origin(t)), e)

law same_head:
  for ls: List<&2, String>
  for +after: String
  for e: {Held.Alone{} == framed(Http.head.coding(Http.head.rest(ls)),
    Http.head.values(Http.head.rest(ls), "content-length")) : Held.Ahead}
  {Http.ask.head(ls, after) == Http.ask.head(ls, "") : Http.Request}

def same_head(ls, after, e):
  match ls:
    case []:
      {==}
    case +h <> +t:
      same_parts(String.split(h, ' '), t, after, e)

# nor what is left: all of it, or nothing
law same_skip:
  for l: Http.Length
  for +after: String
  for e: {Held.Alone{} == Held.held.framed(Step.step.frame.len(l))
    : Held.Ahead}
  {Next.next.length(l, after) == give(Next.next.length(l, ""), after)
    : Maybe<&2, String>}

def same_skip(l, after, e):
  match l:
    case Http.NoLength{}:
      {==}
    case Http.BadLength{}:
      {==}
    case Http.Length{+n}:
      not_alone({Next.next.skip(n, after)
        == give(Next.next.skip(n, ""), after) : Maybe<&2, String>},
        Held.held.octets(n, Nat.is_lt(n, 2147483648n)), e,
        a_length(n, Nat.is_lt(n, 2147483648n)))

# a head with one Content-Length or none, and no coding
law same_agreed:
  for lens: List<&2, String>
  for +after: String
  for e: {Held.Alone{} == framed(Http.NoCoding{}, lens) : Held.Ahead}
  {Next.next.uncoded(lens, after)
    == give(Next.next.uncoded(lens, ""), after) : Maybe<&2, String>}

def same_agreed(lens, after, e):
  match lens:
    case []:
      {==}
    case +v <> vs:
      match vs:
        case []:
          same_skip(Http.clen.read([v]), after, e)
        case _w <> _ws:
          {==}

# a head with nothing to wait for and a Transfer-Encoding is not chunked alone
law same_coded:
  for chunks: Bool
  for one: Bool
  for +most: Nat
  for +after: String
  for e: {Held.Alone{} == framed(Http.coding.of(chunks), []) : Held.Ahead}
  {Next.next.coded(Http.coding.of(chunks), one, most, after)
    == give(Next.next.coded(Http.coding.of(chunks), one, most, ""), after)
    : Maybe<&2, String>}

def same_coded(chunks, one, most, after, e):
  match chunks:
    case False{}:
      {==}
    case True{}:
      not_alone({Next.next.coded(Http.ByChunks{}, one, most, after)
        == give(Next.next.coded(Http.ByChunks{}, one, most, ""), after)
        : Maybe<&2, String>}, Held.Followed{}, e, {==})

law same_left:
  for codings: List<&2, String>
  for lens: List<&2, String>
  for +most: Nat
  for +after: String
  for e: {Held.Alone{} == framed(Http.coding.read(codings), lens) : Held.Ahead}
  {Next.next.left(codings, lens, most, after)
    == give(Next.next.left(codings, lens, most, ""), after)
    : Maybe<&2, String>}

def same_left(codings, lens, most, after, e):
  match codings:
    case []:
      same_agreed(lens, after, e)
    case +c <> cs:
      match cs lens:
        case Nil{} Nil{}:
          same_coded(String.eq(Http.coding.final([c], ""), "chunked"),
            String.eq(String.to_lower(c), "chunked"), most, after, e)
        case Nil{} _n <> _ns:
          {==}
        case _d <> _ds _:
          {==}

# what comes after it, the request not bad
law same_next:
  for bad: Bool
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for e: {Held.Alone{} == framed(Http.head.coding(Http.head.rest(ls)),
    Http.head.values(Http.head.rest(ls), "content-length")) : Held.Ahead}
  {Next.next.of(bad, before, ls, after)
    == D.next(Next.next.of(bad, before, ls, ""), after) : Next.Next}

def same_next(bad, before, ls, after, e):
  match bad:
    case True{}:
      {==}
    case False{}:
      +version = Http.version.of(Http.first(ls))
      +fields = Http.head.rest(ls)
      +codings = Http.head.values(fields, "transfer-encoding")
      +lens = Http.head.values(fields, "content-length")
      when(Bool.and(Next.next.asked(version,
        Http.head.values(fields, "connection")), Next.next.clear(before)),
        String.eq(version, "HTTP/1.0"),
        Next.next.left(codings, lens, Next.next.most(), after),
        Next.next.left(codings, lens, Next.next.most(), ""), after,
        same_left(codings, lens, Next.next.most(), after, e))

law same_alone:
  for fault: Maybe<&2, String>
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for +e: {Held.Alone{} == Held.held.framed(Step.step.frame.head(fault, ls))
    : Held.Ahead}
  {Step.step.asked.of(Http.ask.sound(fault, ls, after), before, ls, after)
    == D.heard(Step.step.asked.of(Http.ask.sound(fault, ls, ""), before, ls,
      ""), after) : Step.Heard}

def same_alone(fault, before, ls, after, e):
  match fault:
    case Some{_why}:
      {==}
    case None{}:
      +req = Http.ask.head(ls, "")
      %Equal.sym(Http.Request, Http.ask.head(ls, after), req,
        same_head(ls, after, e)) :
        {Step.step.asked.of(_, before, ls, after)
          == D.heard(Step.step.asked.of(req, before, ls, ""), after)
          : Step.Heard}
      Equal.cong(Next.Next, Step.Heard, n => Step.Asked{req, n},
        Next.next.of(Step.step.bad(req), before, ls, after),
        D.next(Next.next.of(Step.step.bad(req), before, ls, ""), after),
        same_next(Step.step.bad(req), before, ls, after, e))

def Laws.alone(h, after, e):
  Held.Head{+before, +ls, fault} = h
  same_alone(fault, before, ls, after, e)

# --- a body ---

law held_of:
  for req: Http.Request
  for body: Bytes.Bytes
  for +old: Bool
  for +before: String
  for +ls: List<&2, String>
  for +left: String
  {Held.held.whole.of(req, body, old, before, ls, left)
    == D.held(Held.held.whole.of(req, body, old, before, ls, ""), left)
    : Held.Held}

def held_of(req, body, old, before, ls, left):
  match req:
    case Http.Bad{_why}:
      {==}
    case Http.Request{method, target, headers, text}:
      +version = Http.version.of(Http.first(ls))
      +fields = Http.head.rest(ls)
      +codings = Http.head.values(fields, "transfer-encoding")
      +lens = Http.head.values(fields, "content-length")
      Equal.cong(Next.Next, Held.Held,
        n => Held.Held{Http.Request{method, target, headers, text}, body, n,
          old, ""},
        Held.held.next(False{}, before, ls, left),
        D.next(Held.held.next(False{}, before, ls, ""), left),
        when(Bool.and(Next.next.asked(version,
          Http.head.values(fields, "connection")), Next.next.clear(before)),
          String.eq(version, "HTTP/1.0"),
          Held.held.left(codings, lens, left),
          Held.held.left(codings, lens, ""), left,
          sized_left(codings, lens, left)))

def Laws.sized(w, body, left):
  Held.Want{+before, +ls, _at, _size} = w
  held_of(Held.held.head(ls), body, Step.step.old(ls), before, ls, left)

law chunked_of:
  for req: Http.Request
  for body: Bytes.Bytes
  for +old: Bool
  for +before: String
  for +ls: List<&2, String>
  for +keep: Bool
  for +left: String
  {Held.held.chunked.of.req(req, body, old, before, ls,
      Held.held.chunk.left(keep, left))
    == D.held(Held.held.chunked.of.req(req, body, old, before, ls,
      Held.held.chunk.left(keep, "")), left) : Held.Held}

def chunked_of(req, body, old, before, ls, keep, left):
  match req:
    case Http.Bad{_why}:
      {==}
    case Http.Request{method, target, headers, text}:
      +version = Http.version.of(Http.first(ls))
      +fields = Http.head.rest(ls)
      +codings = Http.head.values(fields, "transfer-encoding")
      +lens = Http.head.values(fields, "content-length")
      Equal.cong(Next.Next, Held.Held,
        n => Held.Held{Http.Request{method, target, headers, text}, body, n,
          old, ""},
        Held.held.chunked.next(False{}, before, ls,
          Held.held.chunk.left(keep, left)),
        D.next(Held.held.chunked.next(False{}, before, ls,
          Held.held.chunk.left(keep, "")), left),
        when(Bool.and(Next.next.asked(version,
          Http.head.values(fields, "connection")), Next.next.clear(before)),
          String.eq(version, "HTTP/1.0"),
          Next.next.chunked(codings, lens,
            Held.held.chunk.left(keep, left)),
          Next.next.chunked(codings, lens,
            Held.held.chunk.left(keep, "")), left,
          chunked_left(codings, lens, keep, left)))

def Laws.chunked(w, body, keep, left):
  Held.Want{+before, +ls, _at, _size} = w
  chunked_of(Held.held.head(ls), body, Step.step.old(ls), before, ls, keep,
    left)
