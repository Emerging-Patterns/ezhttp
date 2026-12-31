# ezhttp/src/headscan: a request's head read in one pass, for the plain head
# that nearly every request has. Where this reads a head at all, what it says
# of it is what src/held.bend says of its lines
# (laws/HeadReadInOnePass.bend); where it does not, the head is read the other
# way. So it decides nothing of its own about a head that is refused.
#
# It reads a head whose every line ends CR LF, holds no other CR and no NUL,
# whose lines after the first are a token, a colon and a value that neither
# starts nor ends with a character `String.trim` drops beyond spaces and
# tabs, and whose first line and framing are those of a request that is taken
# as it stands.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./http.bend as Http
import ./safe.bend as Safe
import ./next.bend as Next
import ./step.bend as Step
import ./held.bend as Held

# where the pass stands: in the first line, after its CR, in a field's name,
# after its colon, in its value, after the CR of its end, or given up. `cur` is
# what has been read of this line's part, the last character first, and `acc`
# the fields so far, the last first
type At is Data:
  First{cur: String}
  FirstLf{cur: String}
  Name{first: String, acc: List<&2, Http.Header>, cur: String}
  Colon{first: String, acc: List<&2, Http.Header>, name: String}
  Value{first: String, acc: List<&2, Http.Header>, name: String, cur: String}
  Lf{first: String, acc: List<&2, Http.Header>}
  Dead{}

# a head read: its first line as String.lines has it, and its fields
type Parsed is Data:
  Parsed{first: String, fields: List<&2, Http.Header>}

# --- the pass ---

# a character of the first line that is no CR
def first.on(bad: Bool, +c: U32, cur: String) -> At:
  match bad:
    case True{}:
      Dead{}
    case False{}:
      First{SCon{Chr{c}, cur}}

# a character of the first line
def first.step(cr: Bool, +c: U32, cur: String) -> At:
  match cr:
    case True{}:
      FirstLf{cur}
    case False{}:
      first.on(Bool.or(U32.is_eq(c, 10), U32.is_eq(c, 0)), c, cur)

# what follows the first line's CR: the line, with it, or nothing
def firstlf.step(lf: Bool, cur: String) -> At:
  match lf:
    case True{}:
      Name{String.reverse(SCon{'\r', cur}), [], ""}
    case False{}:
      Dead{}

# the colon of a field, after the name `cur` if there is one
def name.end(first: String, acc: List<&2, Http.Header>, cur: String) -> At:
  match cur:
    case SNil{}:
      Dead{}
    case SCon{c, t}:
      Colon{first, acc, String.reverse(SCon{c, t})}

# whether a character of a token is not read as a colon once in lower case; a
# match and no closure, as this is asked of every character of a name
def name.lower(ok: Bool, +c: U32) -> Bool:
  match ok:
    case True{}:
      Bool.not(Char.is_eq(Char.to_lower(Chr{c}), ':'))
    case False{}:
      False{}

# whether a name may hold this character: a token's, and none that reads as a
# colon once in lower case, which no token's does, so that a name is compared
# as Http.head.opens compares a line without that having to be proved of them
def name.holds(+c: U32) -> Bool:
  name.lower(Safe.tchar.quick(c), c)

# a character of a name that is no colon
def name.on(
  ok: Bool,
  +c: U32,
  first: String,
  acc: List<&2, Http.Header>,
  cur: String
) -> At:
  match ok:
    case True{}:
      Name{first, acc, SCon{Chr{c}, cur}}
    case False{}:
      Dead{}

# a character of a field's name
def name.step(
  colon: Bool,
  +c: U32,
  first: String,
  acc: List<&2, Http.Header>,
  cur: String
) -> At:
  match colon:
    case True{}:
      name.end(first, acc, cur)
    case False{}:
      name.on(name.holds(c), c, first, acc, cur)

# the fields with the one of this name and value, the value's characters the
# last first, unless the last one is one String.trim would drop
def field.done(
  space: Bool,
  acc: List<&2, Http.Header>,
  name: String,
  back: String
) -> Maybe<&2, List<&2, Http.Header>>:
  match space:
    case True{}:
      None{}
    case False{}:
      Some{Http.H{name, String.reverse(back)} <> acc}

# the same, the blanks after the value left out
def field.kept(
  acc: List<&2, Http.Header>,
  name: String,
  back: String
) -> Maybe<&2, List<&2, Http.Header>>:
  match back:
    case SNil{}:
      field.done(False{}, acc, name, "")
    case SCon{Chr{+c}, t}:
      field.done(Char.is_space(Chr{c}), acc, name, SCon{Chr{c}, t})

# the fields with the one whose value is `cur`, the last character first
def field.of(
  acc: List<&2, Http.Header>,
  name: String,
  cur: String
) -> Maybe<&2, List<&2, Http.Header>>:
  field.kept(acc, name, Http.blanks.skip(cur))

# a line's end after its value
def value.cr(first: String, m: Maybe<&2, List<&2, Http.Header>>) -> At:
  match m:
    case None{}:
      Dead{}
    case Some{acc}:
      Lf{first, acc}

# the first character after a colon that is no CR, once it is known whether it
# is a blank, and whether it ends the pass
def colon.keep(
  drop: Bool,
  bad: Bool,
  +c: U32,
  first: String,
  acc: List<&2, Http.Header>,
  name: String
) -> At:
  match drop bad:
    case True{} _:
      Colon{first, acc, name}
    case False{} True{}:
      Dead{}
    case False{} False{}:
      Value{first, acc, name, SCon{Chr{c}, ""}}

# a character after a colon: the CR of an empty value's line, or the value's
# first, which is no blank nor a character String.trim drops
def colon.step(
  cr: Bool,
  +c: U32,
  first: String,
  acc: List<&2, Http.Header>,
  name: String
) -> At:
  match cr:
    case True{}:
      value.cr(first, field.of(acc, name, ""))
    case False{}:
      colon.keep(Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9)),
        Bool.or(Bool.or(U32.is_eq(c, 10), U32.is_eq(c, 0)),
          Char.is_space(Chr{c})),
        c, first, acc, name)

# a character of a value that is no CR
def value.on(
  bad: Bool,
  +c: U32,
  first: String,
  acc: List<&2, Http.Header>,
  name: String,
  cur: String
) -> At:
  match bad:
    case True{}:
      Dead{}
    case False{}:
      Value{first, acc, name, SCon{Chr{c}, cur}}

# a character of a field's value
def value.step(
  cr: Bool,
  +c: U32,
  first: String,
  acc: List<&2, Http.Header>,
  name: String,
  cur: String
) -> At:
  match cr:
    case True{}:
      value.cr(first, field.of(acc, name, cur))
    case False{}:
      value.on(Bool.or(U32.is_eq(c, 10), U32.is_eq(c, 0)), c, first, acc, name,
        cur)

# what follows the CR of a field's line
def lf.step(lf: Bool, first: String, acc: List<&2, Http.Header>) -> At:
  match lf:
    case True{}:
      Name{first, acc, ""}
    case False{}:
      Dead{}

# the next character, by its code
def step(at: At, +c: U32) -> At:
  match at:
    case First{cur}:
      first.step(U32.is_eq(c, 13), c, cur)
    case FirstLf{cur}:
      firstlf.step(U32.is_eq(c, 10), cur)
    case Name{first, acc, cur}:
      name.step(U32.is_eq(c, 58), c, first, acc, cur)
    case Colon{first, acc, name}:
      colon.step(U32.is_eq(c, 13), c, first, acc, name)
    case Value{first, acc, name, cur}:
      value.step(U32.is_eq(c, 13), c, first, acc, name, cur)
    case Lf{first, acc}:
      lf.step(U32.is_eq(c, 10), first, acc)
    case Dead{}:
      Dead{}

# every character of a text, in a loop
def walk(s: String, at: At) -> At:
  match s:
    case SNil{}:
      at
    case SCon{Chr{c}, t}:
      walk(t, step(at, c))

# the head, its fields the first first
def parsed.of(
  first: String,
  m: Maybe<&2, List<&2, Http.Header>>
) -> Maybe<&2, Parsed>:
  match m:
    case None{}:
      None{}
    case Some{acc}:
      Some{Parsed{first, List.reverse(&2, Http.Header, acc)}}

# what the head's end makes of where the pass stands: a head is cut before the
# CR LF CR LF that ends it, so it ends in a value, or in a first line with no
# other
def finish(at: At) -> Maybe<&2, Parsed>:
  match at:
    case First{cur}:
      Some{Parsed{String.reverse(cur), []}}
    case Colon{first, acc, name}:
      parsed.of(first, field.of(acc, name, ""))
    case Value{first, acc, name, cur}:
      parsed.of(first, field.of(acc, name, cur))
    case FirstLf{_cur}:
      None{}
    case Name{_first, _acc, _cur}:
      None{}
    case Lf{_first, _acc}:
      None{}
    case Dead{}:
      None{}

# a head's text read, when it is a plain one
def scan(before: String) -> Maybe<&2, Parsed>:
  finish(walk(before, First{""}))

# --- what is asked of its fields ---

# whether a field's name is this one, which is in lower case, as
# Http.head.opens asks of a line
def named(want: String, name: String) -> Bool:
  match want name:
    case SNil{} SNil{}:
      True{}
    case SNil{} SCon{c, t}:
      False{}
    case SCon{p, ps} SNil{}:
      False{}
    case SCon{p, ps} SCon{c, cs}:
      Safe.all.step(Char.is_eq(Char.to_lower(c), p), _u => named(ps, cs))

# every value of the fields of a name, in order
def values(fs: List<&2, Http.Header>, +name: String) -> List<&2, String>:
  match fs:
    case []:
      []
    case Http.H{n, v} <> t:
      Next.next.value(named(name, n), v, values(t, name))

# --- the request, when the head is one that is taken ---

# what a request is read as: its method, target and version, its fields, the
# values that frame it and what comes after its head
type Read is Data:
  Read{method: String, target: String, version: String,
    fields: List<&2, Http.Header>, codings: List<&2, String>,
    lengths: List<&2, String>, ahead: Held.Ahead}

# whether there is no reason to refuse
def sound(m: Maybe<&2, String>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_why}:
      False{}

# what is wrong with a Transfer-Encoding, as Http.coding.fault says of lines
def coded(old: Bool, +te: List<&2, String>) -> Maybe<&2, String>:
  match old:
    case False{}:
      None{}
    case True{}:
      Http.fault.when(Http.coding.any(Http.coding.read(te)),
        "an HTTP/1.0 request has a Transfer-Encoding")

# why the head is refused, as Http.head.fault.more and the Host's check say,
# of the values alone
def fault(
  words: List<&2, String>,
  +version: String,
  hosts: List<&2, String>,
  +te: List<&2, String>
) -> Maybe<&2, String>:
  Http.fault.or(Http.host.fault(version, hosts),
    _u => Http.fault.or(coded(String.eq(version, "HTTP/1.0"), te),
      _v => Http.fault.or(Http.fault.when(Bool.not(Http.line.words(words)),
        "the request line is not a method, a target and an HTTP/1 version"),
        _w => Http.fault.when(Nat.is_lt(1n, Http.coding.count(te)),
          "Transfer-Encoding has a coding beside chunked"))))

# the request read, unless it is refused or its target is no path
def read.when(ok: Bool, r: Read) -> Maybe<&2, Read>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Some{r}

# the same, its values looked up
def read.values(
  +words: List<&2, String>,
  method: String,
  +target: String,
  +version: String,
  +fs: List<&2, Http.Header>,
  +te: List<&2, String>,
  +cl: List<&2, String>
) -> Maybe<&2, Read>:
  read.when(Bool.and(Http.target.origin(target),
    sound(fault(words, version, values(fs, "host"), te))),
    Read{method, target, version, fs, te, cl,
      Held.held.framed(Step.step.frame(Http.coding.read(te), cl))})

# the same, given the words of the first line
def read.words(
  +words: List<&2, String>,
  +fs: List<&2, Http.Header>
) -> Maybe<&2, Read>:
  match words:
    case Con{method, Con{target, Con{version, Nil{}}}}:
      read.values(words, method, target,
        Http.first(String.split(version, '\r')), fs,
        values(fs, "transfer-encoding"), values(fs, "content-length"))
    case _:
      None{}

# the same, of a head that was read
def read.parsed(m: Maybe<&2, Parsed>) -> Maybe<&2, Read>:
  match m:
    case None{}:
      None{}
    case Some{p}:
      Parsed{first, fs} = p
      read.words(String.split(first, ' '), fs)

# a head's text read as a request's, when it is a plain one that is taken
def read(before: String) -> Maybe<&2, Read>:
  read.parsed(scan(before))

# --- what the server holds of it (src/held.bend) ---

# what comes after its head
def ahead(r: Read) -> Held.Ahead:
  Read{_m, _t, _v, _fs, _te, _cl, a} = r
  a

# whether its client speaks HTTP/1.0
def old(r: Read) -> Bool:
  Read{_m, _t, version, _fs, _te, _cl, _a} = r
  String.eq(version, "HTTP/1.0")

# whether its connection goes on, `left` being what is left after its body
def after.of(
  +version: String,
  fs: List<&2, Http.Header>,
  left: Unit -> Maybe<&2, String>
) -> Next.Next:
  Next.next.when(Next.next.asked(version, values(fs, "connection")),
    String.eq(version, "HTTP/1.0"), left)

# what comes after a request that may be a bad one
def after.if(
  bad: Bool,
  version: String,
  fs: List<&2, Http.Header>,
  te: List<&2, String>,
  cl: List<&2, String>,
  after: String
) -> Next.Next:
  match bad:
    case True{}:
      Next.Ends{}
    case False{}:
      after.of(version, fs, _u => Next.next.left(te, cl, Next.next.most(),
        after))

# the request of a head with nothing to wait for, given what is after it
def heard(r: Read, +after: String) -> Step.Heard:
  Read{method, target, version, +fs, +te, +cl, _a} = r
  +req = Http.ask.frame(method, target, fs, Http.coding.read(te), cl, after)
  Step.Asked{req, after.if(Step.step.bad(req), version, fs, te, cl, after)}

# what is held of a request whose body, `body`, has all arrived, given the
# text left after it
def whole(r: Read, body: Bytes.Bytes, left: String) -> Held.Held:
  Read{method, target, +version, +fs, te, cl, _a} = r
  Held.Held{Http.Request{method, target, fs, ""}, body,
    after.of(version, fs, _u => Held.held.left(te, cl, left)),
    String.eq(version, "HTTP/1.0"), ""}

# whether a body is still to come after its head when nothing of it is there
def waits(+te: List<&2, String>, +cl: List<&2, String>) -> Bool:
  Bool.not(Step.step.settled(
    Http.hear.body(Step.step.frame(Http.coding.read(te), cl), "")))

# whether `100 Continue` is to be sent when nothing but the head has arrived
def expects(r: Read) -> Bool:
  Read{_m, _t, +version, fs, te, cl, _a} = r
  Safe.all.step(waits(te, cl),
    _u => Safe.all.step(String.eq(version, "HTTP/1.1"),
      _v => Next.next.option(values(fs, "expect"), "100-continue")))

# whether its body is read off its octets as chunks
def chunked(r: Read) -> Bool:
  Read{_m, _t, _v, _fs, te, cl, _a} = r
  Held.held.chunked.of(Step.step.frame(Http.coding.read(te), cl))

# what is held of a chunked request whose body, `body`, has all arrived,
# given the text left after it, when that may be taken as what is next
def chunks(r: Read, body: Bytes.Bytes, left: Maybe<&2, String>) -> Held.Held:
  Read{method, target, +version, +fs, te, cl, _a} = r
  Held.Held{Http.Request{method, target, fs, ""}, body,
    after.of(version, fs, _u => Next.next.chunked(te, cl, left)),
    String.eq(version, "HTTP/1.0"), ""}
