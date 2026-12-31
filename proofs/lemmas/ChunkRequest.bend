# a request whose head frames its body by chunks, read as text: what is heard
# of it is the head's request with what the chunks read as, and what comes
# after it is what next.bend leaves after them
import Base
import ../../src/http.bend as Http
import ../../src/next.bend as Next
import ../../src/step.bend as Step
import ../../src/held.bend as Held
import ../../laws/defs/HeldRequests.bend as D
import ./BaseEqualities.bend as M1
import ./ChunksSettled.bend as C
import ./CutBackTogether.bend as Cut
import ./LoopsAreWalks.bend as L
import ./ChunkSplit.bend as Split
import ./ChunkShort.bend as Short
import ./ChunkShorter.bend as Shorter
import ./ChunkRefusal.bend as Refusal

# what a body reads as, under a head's request
def by(req: Http.Request, read: C.Read) -> Http.Request:
  match req:
    case Http.Bad{why}:
      Http.Bad{why}
    case Http.Request{method, target, headers, _body}:
      match read:
        case C.Yes{data}:
          Http.Request{method, target, headers, data}
        case C.No{why}:
          Http.Bad{why}

# what a text reads as, chunk by chunk
def read.of(t: String) -> C.Read:
  +s = t
  C.read(String.length(s), Http.divide(s, "\r\n"))

# --- the head's request ---

# the chunks of a request, as ask reads them
law chunks.scanned:
  for +m: String
  for +t: String
  for +hs: List<&2, Http.Header>
  for +body: String
  for sc: Maybe<&2, String>
  for +d: String
  for +ed: {Http.dechunk(body) == d : String}
  {Http.ask.chunked(m, t, hs, body, sc)
    == by(Http.Request{m, t, hs, ""}, C.both(sc, d)) : Http.Request}

def chunks.scanned(m, t, hs, body, sc, d, ed):
  match sc:
    case None{}:
      Equal.cong(String, Http.Request, v => Http.Request{m, t, hs, v},
        Http.dechunk(body), d, ed)
    case Some{_why}:
      {==}

law chunks.is:
  for +m: String
  for +t: String
  for +hs: List<&2, Http.Header>
  for +body: String
  {Http.ask.chunks(m, t, hs, body)
    == by(Http.Request{m, t, hs, ""}, read.of(body)) : Http.Request}

def chunks.is(m, t, hs, body):
  +n = String.length(body)
  +c = Http.divide(body, "\r\n")
  +d = Http.chunks(n, c)
  Equal.trans(Http.Request, Http.ask.chunks(m, t, hs, body),
    by(Http.Request{m, t, hs, ""}, C.both(Http.chunks.scan(n, c), d)),
    by(Http.Request{m, t, hs, ""}, read.of(body)),
    chunks.scanned(m, t, hs, body, Http.chunks.scan(n, c), d,
      L.dechunk(body)),
    Equal.cong(C.Read, Http.Request, r => by(Http.Request{m, t, hs, ""}, r),
      C.both(Http.chunks.scan(n, c), d), C.read(n, c), C.read_is(n, c)))

# a Content-Length never frames by chunks
law len.not:
  for l: Http.Length
  {Held.held.chunked.of(Step.step.frame.len(l)) == False{} : Bool}

def len.not(l):
  match l:
    case Http.NoLength{}:
      {==}
    case Http.Length{_n}:
      {==}
    case Http.BadLength{}:
      {==}

law agree.is:
  for +m: String
  for +t: String
  for +hs: List<&2, Http.Header>
  for te: Http.Coding
  for +lens: List<&2, String>
  for ok: Bool
  for +body: String
  for +e: {Held.held.chunked.of(Step.step.frame.agree(te, lens, ok))
    == True{} : Bool}
  {Http.ask.agree(m, t, hs, te, lens, body, ok)
    == by(Http.Request{m, t, hs, ""}, read.of(body)) : Http.Request}

law clash.is:
  for +m: String
  for +t: String
  for +hs: List<&2, Http.Header>
  for present: Bool
  for +body: String
  for e: {Held.held.chunked.of(Step.step.frame.clash(present)) == True{}
    : Bool}
  {Http.ask.te.clash(m, t, hs, body, present)
    == by(Http.Request{m, t, hs, ""}, read.of(body)) : Http.Request}

def clash.is(m, t, hs, present, body, e):
  match present:
    case True{}:
      M1.eq.bit.absurd(&2, {Http.ask.te.clash(m, t, hs, body, True{})
          == by(Http.Request{m, t, hs, ""}, read.of(body)) : Http.Request}, e)
    case False{}:
      chunks.is(m, t, hs, body)

def agree.is(m, t, hs, te, lens, ok, body, e):
  match te ok:
    case +te False{}:
      M1.eq.bit.absurd(&2, {Http.ask.agree(m, t, hs, te, lens, body, False{})
          == by(Http.Request{m, t, hs, ""}, read.of(body)) : Http.Request}, e)
    case Http.NoCoding{} True{}:
      M1.eq.bit.absurd(&2, {Http.ask.len(m, t, hs, Http.clen.read(lens), body)
          == by(Http.Request{m, t, hs, ""}, read.of(body)) : Http.Request},
        Equal.trans(Bool, False{},
          Held.held.chunked.of(Step.step.frame.len(Http.clen.read(lens))),
          True{}, Equal.sym(Bool,
            Held.held.chunked.of(Step.step.frame.len(Http.clen.read(lens))),
            False{}, len.not(Http.clen.read(lens))), e))
    case Http.OtherCoding{} True{}:
      M1.eq.bit.absurd(&2, {Http.Bad{"Transfer-Encoding is not chunked"}
          == by(Http.Request{m, t, hs, ""}, read.of(body)) : Http.Request}, e)
    case Http.ByChunks{} True{}:
      clash.is(m, t, hs, Http.clen.any(lens), body, e)

law aimed.is:
  for +m: String
  for aimed: Http.Aimed
  for +ls: List<&2, String>
  for +body: String
  for +e: {Held.held.chunked.of(Step.step.frame(Http.head.coding(ls),
    Http.head.values(ls, "content-length"))) == True{} : Bool}
  {by(Held.held.aimed(m, aimed), read.of(body))
    == Http.ask.aimed(m, aimed, ls, body) : Http.Request}

def aimed.is(m, aimed, ls, body, e):
  match aimed:
    case Http.Aimed{+t, +hs}:
      +lens = Http.head.values(ls, "content-length")
      Equal.sym(Http.Request, Http.ask.agree(m, t, hs, Http.head.coding(ls),
          lens, body, Http.clen.agree(lens)),
        by(Http.Request{m, t, hs, ""}, read.of(body)),
        agree.is(m, t, hs, Http.head.coding(ls), lens, Http.clen.agree(lens),
          body, e))

law origin.is:
  for +m: String
  for +t: String
  for +ls: List<&2, String>
  for ok: Bool
  for +body: String
  for +e: {Held.held.chunked.of(Step.step.frame(Http.head.coding(ls),
    Http.head.values(ls, "content-length"))) == True{} : Bool}
  {by(Held.held.origin(m, t, ls, ok), read.of(body))
    == Http.ask.origin(m, t, ls, body, ok) : Http.Request}

def origin.is(m, t, ls, ok, body, e):
  match ok:
    case False{}:
      {==}
    case True{}:
      aimed.is(m, Http.target.taken(Http.target.origin(t), m, t,
        Http.head.list(ls)), ls, body, e)

law parts.is:
  for ps: List<&2, String>
  for +ls: List<&2, String>
  for +body: String
  for +e: {Held.held.chunked.of(Step.step.frame(Http.head.coding(ls),
    Http.head.values(ls, "content-length"))) == True{} : Bool}
  {by(Held.held.parts(ps, ls), read.of(body)) == Http.ask.parts(ps, ls, body)
    : Http.Request}

def parts.is(ps, ls, body, e):
  match ps:
    case []:
      {==}
    case Con{_m, Nil{}}:
      {==}
    case Con{+m, Con{+t, _v}}:
      origin.is(m, t, ls, Http.target.form(m, t, Http.target.origin(t)), body,
        e)

# a head framed by chunks is one that is not refused
law sound.is:
  for ls: List<&2, String>
  for fault: Maybe<&2, String>
  for +body: String
  for +e: {Held.held.chunked.of(Step.step.frame.head(fault, ls)) == True{}
    : Bool}
  {Http.ask.sound(fault, ls, body)
    == by(Held.held.head(ls), read.of(body)) : Http.Request}

def sound.is(ls, fault, body, e):
  match ls fault:
    case +ls Some{+why}:
      M1.eq.bit.absurd(&2, {Http.Bad{why}
          == by(Held.held.head(ls), read.of(body)) : Http.Request}, e)
    case Nil{} None{}:
      {==}
    case Con{+h, +t} None{}:
      Equal.sym(Http.Request, by(Held.held.parts(String.split(h, ' '), t),
          read.of(body)), Http.ask.parts(String.split(h, ' '), t, body),
        parts.is(String.split(h, ' '), t, body, e))

# --- what comes after it ---

law left.is:
  for codings: List<&2, String>
  for +lens: List<&2, String>
  for +most: Nat
  for +body: String
  for +e: {Held.held.chunked.of(Step.step.frame(Http.coding.read(codings),
    lens)) == True{} : Bool}
  {Next.next.left(codings, lens, most, body)
    == Next.next.chunked(codings, lens, Next.next.chunks(most, body))
    : Maybe<&2, String>}

# a head that says nothing of its coding is not framed by chunks
law uncoded.not:
  for lens: List<&2, String>
  for ok: Bool
  {Held.held.chunked.of(Step.step.frame.agree(Http.NoCoding{}, lens, ok))
    == False{} : Bool}

def uncoded.not(lens, ok):
  match ok:
    case False{}:
      {==}
    case True{}:
      len.not(Http.clen.read(lens))

law coded.is:
  for te: Http.Coding
  for one: Bool
  for +most: Nat
  for +body: String
  {Next.next.coded(te, one, most, body)
    == Next.next.chunked.coded(te, one, Next.next.chunks(most, body))
    : Maybe<&2, String>}

def coded.is(te, one, most, body):
  match te one:
    case Http.ByChunks{} True{}:
      {==}
    case Http.ByChunks{} False{}:
      {==}
    case Http.NoCoding{} _:
      {==}
    case Http.OtherCoding{} _:
      {==}

def left.is(codings, lens, most, body, e):
  match codings:
    case []:
      M1.eq.bit.absurd(&2, {Next.next.uncoded(lens, body) == None{}
          : Maybe<&2, String>},
        Equal.trans(Bool, False{}, Held.held.chunked.of(Step.step.frame.agree(
            Http.NoCoding{}, lens, Http.clen.agree(lens))), True{},
          Equal.sym(Bool, Held.held.chunked.of(Step.step.frame.agree(
              Http.NoCoding{}, lens, Http.clen.agree(lens))), False{},
            uncoded.not(lens, Http.clen.agree(lens))), e))
    case +c <> cs:
      match cs lens:
        case Nil{} Nil{}:
          coded.is(Http.coding.read([c]),
            String.eq(String.to_lower(c), "chunked"), most, body)
        case Nil{} _n <> _ns:
          {==}
        case _d <> _ds _:
          {==}

# --- the head again, before another body ---

# a head that is framed by chunks is framed so as a value
law framed.is:
  for f: Http.Frame
  for e: {Held.held.chunked.of(f) == True{} : Bool}
  {Http.Chunked{} == f : Http.Frame}

def framed.is(f, e):
  match f:
    case Http.Chunked{}:
      {==}
    case Http.Bare{}:
      M1.eq.bit.absurd(&2, {Http.Chunked{} == Http.Bare{} : Http.Frame}, e)
    case Http.Sized{n}:
      M1.eq.bit.absurd(&2, {Http.Chunked{} == Http.Sized{n} : Http.Frame}, e)
    case Http.Closed{}:
      M1.eq.bit.absurd(&2, {Http.Chunked{} == Http.Closed{} : Http.Frame}, e)

def cut.is(c: Http.Cut) -> Bool:
  match c:
    case Http.NoCut{}:
      False{}
    case Http.Cut{_b, _a}:
      True{}

def nil(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{_h, _t}:
      False{}

def is.empty(c: Http.Cut) -> Bool:
  match c:
    case Http.NoCut{}:
      False{}
    case Http.Cut{b, _a}:
      nil(b)

def part.after(c: Http.Cut) -> String:
  match c:
    case Http.NoCut{}:
      ""
    case Http.Cut{_b, a}:
      a

def part.before(c: Http.Cut) -> String:
  match c:
    case Http.NoCut{}:
      ""
    case Http.Cut{b, _a}:
      b

# a text with a CR LF and then a head cuts as the head does
law drop.none:
  for s: String
  {String.drop(s, 0n) == s : String}

def drop.none(s):
  match s:
    case SNil{}:
      {==}
    case SCon{_h, _t}:
      {==}

law inner.cut:
  for c: Http.Cut
  for +u: String
  for +body: String
  for +e: {Http.Cut{SCon{'\r', SCon{'\n', u}}, body}
    == Http.divide.push('\r', Http.divide.push('\n', c)) : Http.Cut}
  {c == Http.Cut{u, body} : Http.Cut}

def inner.cut(c, u, body, e):
  match c:
    case Http.NoCut{}:
      M1.eq.bit.absurd(&2, {Http.NoCut{} == Http.Cut{u, body} : Http.Cut},
        Equal.cong(Http.Cut, Bool, x => cut.is(x),
          Http.NoCut{}, Http.Cut{SCon{'\r', SCon{'\n', u}}, body},
          Equal.sym(Http.Cut, Http.Cut{SCon{'\r', SCon{'\n', u}}, body},
            Http.NoCut{}, e)))
    case Http.Cut{+x, +y}:
      +pushed = {Http.Cut{SCon{'\r', SCon{'\n', x}}, y} : Http.Cut}
      +left = {Http.Cut{SCon{'\r', SCon{'\n', u}}, body} : Http.Cut}
      +eb = {Equal.cong(Http.Cut, String, v => String.drop(part.before(v), 2n),
        left, pushed, e)
        : {String.drop(u, 0n) == String.drop(x, 0n) : String}}
      +ea = {Equal.cong(Http.Cut, String, v => part.after(v), left, pushed, e)
        : {body == y : String}}
      +ex = {Equal.trans(String, x, String.drop(x, 0n), u,
        Equal.sym(String, String.drop(x, 0n), x, drop.none(x)),
        Equal.trans(String, String.drop(x, 0n), String.drop(u, 0n), u,
          Equal.sym(String, String.drop(u, 0n), String.drop(x, 0n), eb),
          drop.none(u))) : {x == u : String}}
      %Equal.sym(String, x, u, ex)
        : {Http.Cut{_, y} == Http.Cut{u, body} : Http.Cut}
      %ea : {Http.Cut{u, _} == Http.Cut{u, body} : Http.Cut}
      {==}

# the head after a blank line has none in front of it that would end it early
law no.hit:
  for hit: Bool
  for +u: String
  for +body: String
  for e: {Http.Cut{SCon{'\r', SCon{'\n', u}}, body}
    == Http.divide.step(hit, '\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)},
      4n, _u => Http.divide.go(SCon{'\n', u ++ ("\r\n\r\n" ++ body)},
        "\r\n\r\n", 4n)) : Http.Cut}
  {hit == False{} : Bool}

def no.hit(hit, u, body, e):
  match hit:
    case False{}:
      {==}
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.cong(Http.Cut, Bool, c => is.empty(c),
          Http.Cut{SCon{'\r', SCon{'\n', u}}, body},
          Http.divide.step(True{}, '\r',
            SCon{'\n', u ++ ("\r\n\r\n" ++ body)}, 4n,
            _u => Http.divide.go(SCon{'\n', u ++ ("\r\n\r\n" ++ body)},
              "\r\n\r\n", 4n)), e))

law led.walk:
  for +u: String
  for +body: String
  for +e: {Http.Cut{SCon{'\r', SCon{'\n', u}}, body}
    == Http.divide(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
      "\r\n\r\n") : Http.Cut}
  {Http.Cut{SCon{'\r', SCon{'\n', u}}, body}
    == Http.divide.go(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
      "\r\n\r\n", 4n) : Http.Cut}

def led.walk(u, body, e):
  +s = {SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}} : String}
  Equal.trans(Http.Cut, Http.Cut{SCon{'\r', SCon{'\n', u}}, body},
    Http.divide(s, "\r\n\r\n"), Http.divide.go(s, "\r\n\r\n", 4n), e,
    Equal.sym(Http.Cut, Http.divide.go(s, "\r\n\r\n", 4n),
      Http.divide(s, "\r\n\r\n"), L.walk(s, "\r\n\r\n")))

law led.miss:
  for +u: String
  for +body: String
  for +e: {Http.Cut{SCon{'\r', SCon{'\n', u}}, body}
    == Http.divide(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
      "\r\n\r\n") : Http.Cut}
  {String.starts_with(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
    "\r\n\r\n") == False{} : Bool}

def led.miss(u, body, e):
  no.hit(String.starts_with(SCon{'\r', SCon{'\n',
    u ++ ("\r\n\r\n" ++ body)}}, "\r\n\r\n"), u, body,
    led.walk(u, body, e))

law led.cut:
  for +u: String
  for +body: String
  for +e: {Http.Cut{SCon{'\r', SCon{'\n', u}}, body}
    == Http.divide(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
      "\r\n\r\n") : Http.Cut}
  {Http.divide(u ++ ("\r\n\r\n" ++ body), "\r\n\r\n") == Http.Cut{u, body}
    : Http.Cut}

def led.cut(u, body, e):
  +r = u ++ ("\r\n\r\n" ++ body)
  +s = {SCon{'\r', SCon{'\n', r}} : String}
  +l = {Http.Cut{SCon{'\r', SCon{'\n', u}}, body} : Http.Cut}
  +w = {led.walk(u, body, e)
    : {l == Http.divide.step(String.starts_with(s, "\r\n\r\n"), '\r',
      SCon{'\n', r}, 4n,
      _u => Http.divide.go(SCon{'\n', r}, "\r\n\r\n", 4n)) : Http.Cut}}
  +pushed = {Equal.trans(Http.Cut, l,
    Http.divide.step(String.starts_with(s, "\r\n\r\n"), '\r',
      SCon{'\n', r}, 4n,
      _u => Http.divide.go(SCon{'\n', r}, "\r\n\r\n", 4n)),
    Http.divide.step(False{}, '\r', SCon{'\n', r}, 4n,
      _u => Http.divide.go(SCon{'\n', r}, "\r\n\r\n", 4n)), w,
    Equal.cong(Bool, Http.Cut, h => Http.divide.step(h, '\r', SCon{'\n', r},
        4n, _u => Http.divide.go(SCon{'\n', r}, "\r\n\r\n", 4n)),
      String.starts_with(s, "\r\n\r\n"), False{}, led.miss(u, body, e)))
    : {l == Http.divide.push('\r', Http.divide.push('\n',
      Http.divide.go(r, "\r\n\r\n", 4n))) : Http.Cut}}
  Equal.trans(Http.Cut, Http.divide(r, "\r\n\r\n"),
    Http.divide.go(r, "\r\n\r\n", 4n), Http.Cut{u, body},
    Equal.sym(Http.Cut, Http.divide.go(r, "\r\n\r\n", 4n),
      Http.divide(r, "\r\n\r\n"), L.walk(r, "\r\n\r\n")),
    inner.cut(Http.divide.go(r, "\r\n\r\n", 4n), u, body, pushed))

law led.clear:
  for blank: Bool
  for +u: String
  for +body: String
  for +eb: {blank == String.starts_with(u, "\r\n") : Bool}
  for +e: {Http.Cut{SCon{'\r', SCon{'\n', u}}, body}
    == Http.divide(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
      "\r\n\r\n") : Http.Cut}
  {blank == False{} : Bool}

def led.clear(blank, u, body, eb, e):
  match blank:
    case False{}:
      {==}
    case True{}:
      +w = String.drop(u, 2n)
      +eu = {Split.starts.crlf(u, Equal.sym(Bool, True{},
        String.starts_with(u, "\r\n"), eb))
        : {SCon{'\r', SCon{'\n', w}} == u : String}}
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.trans(Bool, False{},
          String.starts_with(SCon{'\r', SCon{'\n',
            u ++ ("\r\n\r\n" ++ body)}}, "\r\n\r\n"), True{},
          Equal.sym(Bool, String.starts_with(SCon{'\r', SCon{'\n',
              u ++ ("\r\n\r\n" ++ body)}}, "\r\n\r\n"), False{},
            led.miss(u, body, e)),
          Equal.cong(String, Bool, v => String.starts_with(SCon{'\r',
              SCon{'\n', v ++ ("\r\n\r\n" ++ body)}}, "\r\n\r\n"), u,
            SCon{'\r', SCon{'\n', w}},
            Equal.sym(String, SCon{'\r', SCon{'\n', w}}, u, eu))))

# --- the head again, before another body ---

# a head cut from a request, without the blank line before it, is cut as such
# off the front of any text, and no more of it goes when that is done again
law again.at:
  for blank: Bool
  for +raw: String
  for +before: String
  for +body: String
  for +tail: String
  for +eb: {blank == String.starts_with(before, "\r\n") : Bool}
  for +ec: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n")
    : Http.Cut}
  {Http.divide(Http.head.open.step(blank, before) ++ ("\r\n\r\n" ++ tail),
    "\r\n\r\n") == Http.Cut{Http.head.open.step(blank, before), tail}
    : Http.Cut}

law led.of:
  for +raw: String
  for +before: String
  for +body: String
  for +eb: {True{} == String.starts_with(before, "\r\n") : Bool}
  for +ec: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n")
    : Http.Cut}
  {Http.Cut{SCon{'\r', SCon{'\n', String.drop(before, 2n)}}, body}
    == Http.divide(SCon{'\r', SCon{'\n',
      String.drop(before, 2n) ++ ("\r\n\r\n" ++ body)}}, "\r\n\r\n")
    : Http.Cut}

def led.of(raw, before, body, eb, ec):
  +u = String.drop(before, 2n)
  +led = {SCon{'\r', SCon{'\n', u}} : String}
  +es = {Split.starts.crlf(before, Equal.sym(Bool, True{},
    String.starts_with(before, "\r\n"), eb)) : {led == before : String}}
  +er = {Equal.trans(String, led ++ ("\r\n\r\n" ++ body),
    before ++ ("\r\n\r\n" ++ body), raw,
    Equal.cong(String, String, v => v ++ ("\r\n\r\n" ++ body), led, before,
      es), Cut.whole(raw, "\r\n\r\n", before, body, ec))
    : {SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}} == raw : String}}
  +one = {Equal.cong(String, Http.Cut, v => Http.Cut{v, body}, led, before, es)
    : {Http.Cut{led, body} == Http.Cut{before, body} : Http.Cut}}
  Equal.trans(Http.Cut, Http.Cut{led, body}, Http.Cut{before, body},
    Http.divide(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
      "\r\n\r\n"), one,
    Equal.trans(Http.Cut, Http.Cut{before, body},
      Http.divide(raw, "\r\n\r\n"),
      Http.divide(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
        "\r\n\r\n"), ec,
      Equal.cong(String, Http.Cut, v => Http.divide(v, "\r\n\r\n"), raw,
        SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
        Equal.sym(String, SCon{'\r', SCon{'\n',
          u ++ ("\r\n\r\n" ++ body)}}, raw, er))))

def again.at(blank, raw, before, body, tail, eb, ec):
  match blank:
    case False{}:
      Cut.again(raw, '\r', "\n\r\n", before, body, tail, ec)
    case True{}:
      +u = String.drop(before, 2n)
      +led = {led.of(raw, before, body, eb, ec)
        : {Http.Cut{SCon{'\r', SCon{'\n', u}}, body}
          == Http.divide(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
            "\r\n\r\n") : Http.Cut}}
      +r = u ++ ("\r\n\r\n" ++ body)
      Cut.again(r, '\r', "\n\r\n", u, body, tail,
        Equal.sym(Http.Cut, Http.divide(r, "\r\n\r\n"), Http.Cut{u, body},
          led.cut(u, body, led)))

law again.cut:
  for +raw: String
  for +before: String
  for +body: String
  for +tail: String
  for +ec: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n")
    : Http.Cut}
  {Http.divide(Http.head.open(before) ++ ("\r\n\r\n" ++ tail),
    "\r\n\r\n") == Http.Cut{Http.head.open(before), tail} : Http.Cut}

def again.cut(raw, before, body, tail, ec):
  again.at(String.starts_with(before, "\r\n"), raw, before, body, tail, {==},
    ec)

law opened.at:
  for blank: Bool
  for +raw: String
  for +before: String
  for +body: String
  for +eb: {blank == String.starts_with(before, "\r\n") : Bool}
  for +ec: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n")
    : Http.Cut}
  {Http.head.open(Http.head.open.step(blank, before))
    == Http.head.open.step(blank, before) : String}

def opened.at(blank, raw, before, body, eb, ec):
  match blank:
    case False{}:
      Equal.cong(Bool, String, v => Http.head.open.step(v, before),
        String.starts_with(before, "\r\n"), False{},
        Equal.sym(Bool, False{}, String.starts_with(before, "\r\n"), eb))
    case True{}:
      +u = String.drop(before, 2n)
      +led = {led.of(raw, before, body, eb, ec)
        : {Http.Cut{SCon{'\r', SCon{'\n', u}}, body}
          == Http.divide(SCon{'\r', SCon{'\n', u ++ ("\r\n\r\n" ++ body)}},
            "\r\n\r\n") : Http.Cut}}
      Equal.cong(Bool, String, v => Http.head.open.step(v, u),
        String.starts_with(u, "\r\n"), False{},
        led.clear(String.starts_with(u, "\r\n"), u, body, {==}, led))

law opened:
  for +raw: String
  for +before: String
  for +body: String
  for +ec: {Http.Cut{before, body} == Http.divide(raw, "\r\n\r\n")
    : Http.Cut}
  {Http.head.open(Http.head.open(before)) == Http.head.open(before) : String}

def opened(raw, before, body, ec):
  opened.at(String.starts_with(before, "\r\n"), raw, before, body, {==}, ec)

# what comes after such a request is what next.bend leaves after the chunks,
# whatever the number of them it follows
law next.is:
  for +before: String
  for +ls: List<&2, String>
  for +most: Nat
  for +body: String
  for +e: {Held.held.chunked.of(Step.step.frame(
    Http.head.coding(Http.head.rest(ls)),
    Http.head.values(Http.head.rest(ls), "content-length"))) == True{} : Bool}
  {Next.next.lined.by(before, ls,
      _u => Next.next.left(
        Http.head.values(Http.head.rest(ls), "transfer-encoding"),
        Http.head.values(Http.head.rest(ls), "content-length"), most, body))
    == Held.held.chunked.next(False{}, before, ls,
      Next.next.chunks(most, body)) : Next.Next}

def next.is(before, ls, most, body, e):
  +codings = Http.head.values(Http.head.rest(ls), "transfer-encoding")
  +lens = Http.head.values(Http.head.rest(ls), "content-length")
  Equal.cong(Maybe<&2, String>, Next.Next,
    v => Next.next.lined.by(before, ls, _u => v),
    Next.next.left(codings, lens, most, body),
    Next.next.chunked(codings, lens, Next.next.chunks(most, body)),
    left.is(codings, lens, most, body, e))
