# proofs of laws/ChunkedOnlyWhenLastCoding.bend
import Base
import ../src/http.bend as Http
import ../laws/ChunkedOnlyWhenLastCoding.bend as Laws
import ../laws/SplitAtCharacter.bend as Split
import ../laws/defs/CharacterAbsent.bend as D1
import ../laws/defs/LastCoding.bend as D
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/EqualMeansOne.bend as One
import ./lemmas/TrimmedBlanks.bend as Trim

# --- the last item of a list ---

law last_app:
  for a: List<&2, String>
  for +b: List<&2, String>
  for +sofar: String
  {Http.coding.last(List.append(&2, String, a, b), sofar)
    == Http.coding.last(b, Http.coding.last(a, sofar)) : String}

def last_app(a, b, sofar):
  match a:
    case []:
      {==}
    case +h <> t:
      +item = String.to_lower(Http.blanks.trim(h))
      last_app(t, b, Http.coding.step(String.is_empty(item), item, sofar))

law final_snoc:
  for vs: List<&2, String>
  for +w: String
  for +sofar: String
  {Http.coding.final(List.append(&2, String, vs, [w]), sofar)
    == Http.coding.last(String.split(w, ','), Http.coding.final(vs, sofar))
    : String}

def final_snoc(vs, w, sofar):
  match vs:
    case []:
      {==}
    case +h <> t:
      final_snoc(t, w, Http.coding.last(String.split(h, ','), sofar))

# fields ending in w are read by the last item of w, or of those before
law read_snoc:
  for vs: List<&2, String>
  for +w: String
  {Http.coding.read(List.append(&2, String, vs, [w]))
    == Http.coding.of(String.eq(Http.coding.last(String.split(w, ','),
      Http.coding.final(vs, "")), "chunked")) : Http.Coding}

def read_snoc(vs, w):
  match vs:
    case []:
      {==}
    case +h <> +t:
      Equal.cong(String, Http.Coding,
        s => Http.coding.of(String.eq(s, "chunked")),
        Http.coding.final(List.append(&2, String, h <> t, [w]), ""),
        Http.coding.last(String.split(w, ','), Http.coding.final(h <> t, "")),
        final_snoc(h <> t, w, ""))

# --- an item with blanks around it ---

law avoids_app:
  for a: String
  for +b: String
  for +c: Char
  for ea: {D1.avoids(a, c) == True{} : Bool}
  for +eb: {D1.avoids(b, c) == True{} : Bool}
  {D1.avoids(a ++ b, c) == True{} : Bool}

def avoids_app(a, b, c, ea, eb):
  match a:
    case SNil{}:
      eb
    case SCon{+h, +t}:
      +e = ea
      +here = Bool.not(Char.is_eq(h, c))
      Trim.both(here, D1.avoids(t ++ b, c),
        M1.eq.and.left(here, D1.avoids(t, c), e),
        avoids_app(t, b, c, M1.eq.and.right(here, D1.avoids(t, c), e), eb))

# a blank is no comma
law blank_comma:
  for +h: Char
  for k: Bool
  for ek: {k == Char.is_eq(h, ',') : Bool}
  for +eh: {D.blank(h) == True{} : Bool}
  {Bool.not(k) == True{} : Bool}

def blank_comma(h, k, ek, eh):
  match k:
    case False{}:
      {==}
    case True{}:
      M1.eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.trans(Bool, False{}, D.blank(h), True{},
          Equal.cong(Char, Bool, x => D.blank(x), ',', h,
            Equal.sym(Char, h, ',', One.char_eq_true(h, ',',
              Equal.sym(Bool, True{}, Char.is_eq(h, ','), ek)))), eh))

law blanks_avoid:
  for p: String
  for +ep: {D.blanks(p) == True{} : Bool}
  {D1.avoids(p, ',') == True{} : Bool}

def blanks_avoid(p, ep):
  match p:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Trim.both(Bool.not(Char.is_eq(h, ',')), D1.avoids(t, ','),
        blank_comma(h, Char.is_eq(h, ','), {==},
          M1.eq.and.left(D.blank(h), D.blanks(t), ep)),
        blanks_avoid(t, M1.eq.and.right(D.blank(h), D.blanks(t), ep)))

# neither, so not the second
law not_mid:
  for a: Bool
  for b: Bool
  for c: Bool
  for e: {Bool.not(Bool.or(a, Bool.or(b, c))) == True{} : Bool}
  {Bool.not(b) == True{} : Bool}

def not_mid(a, b, c, e):
  match a:
    case True{}:
      M1.eq.bit.absurd(&2, {Bool.not(b) == True{} : Bool}, e)
    case False{}:
      match b:
        case True{}:
          e
        case False{}:
          {==}

law item_avoid:
  for x: String
  for +ex: {D.item(x) == True{} : Bool}
  {D1.avoids(x, ',') == True{} : Bool}

def item_avoid(x, ex):
  match x:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      +comma = Char.is_eq(h, ',')
      +cr = Char.is_eq(h, '\r')
      +here = Bool.not(Bool.or(D.blank(h), Bool.or(comma, cr)))
      Trim.both(Bool.not(comma), D1.avoids(t, ','),
        not_mid(D.blank(h), comma, cr, M1.eq.and.left(here, D.item(t), ex)),
        item_avoid(t, M1.eq.and.right(here, D.item(t), ex)))

# the coding by a verdict is what the law calls it
law of_named:
  for b: Bool
  {Http.coding.of(b) == D.named(b) : Http.Coding}

def of_named(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law lower_some:
  for x: String
  for en: {False{} == String.is_empty(x) : Bool}
  {String.is_empty(String.to_lower(x)) == False{} : Bool}

def lower_some(x, en):
  match x:
    case SNil{}:
      Equal.sym(Bool, False{}, True{}, en)
    case SCon{h, t}:
      {==}

# a padded item is the last one
law last_padded:
  for +p: String
  for +x: String
  for +q: String
  for +sofar: String
  for +ep: {D.blanks(p) == True{} : Bool}
  for +ex: {D.item(x) == True{} : Bool}
  for +en: {False{} == String.is_empty(x) : Bool}
  for +eq: {D.blanks(q) == True{} : Bool}
  {Http.coding.last(String.split(p ++ (x ++ q), ','), sofar)
    == String.to_lower(x) : String}

def last_padded(p, x, q, sofar, ep, ex, en, eq):
  +w = p ++ (x ++ q)
  +low = String.to_lower(x)
  Equal.trans(String, Http.coding.last(String.split(w, ','), sofar),
    Http.coding.last([w], sofar), low,
    Equal.cong(List<&2, String>, String, r => Http.coding.last(r, sofar),
      String.split(w, ','), [w],
      Split.split_whole(w, ',', avoids_app(p, x ++ q, ',', blanks_avoid(p, ep),
        avoids_app(x, q, ',', item_avoid(x, ex), blanks_avoid(q, eq))))),
    Equal.trans(String, Http.coding.last([w], sofar),
      Http.coding.step(String.is_empty(low), low, sofar), low,
      Equal.cong(String, String,
        s => Http.coding.step(String.is_empty(String.to_lower(s)),
          String.to_lower(s), sofar),
        Http.blanks.trim(w), x, Trim.trim_item(p, x, q, ep, ex, en, eq)),
      Equal.cong(Bool, String, b => Http.coding.step(b, low, sofar),
        String.is_empty(low), False{}, lower_some(x, en))))

# --- the laws ---

law item_read:
  for +vs: List<&2, String>
  for +w: String
  for +low: String
  for e: {Http.coding.last(String.split(w, ','), Http.coding.final(vs, ""))
    == low : String}
  {Http.coding.read(List.append(&2, String, vs, [w]))
    == D.named(String.eq(low, "chunked")) : Http.Coding}

def item_read(vs, w, low, e):
  Equal.trans(Http.Coding, Http.coding.read(List.append(&2, String, vs, [w])),
    Http.coding.of(String.eq(Http.coding.last(String.split(w, ','),
      Http.coding.final(vs, "")), "chunked")),
    D.named(String.eq(low, "chunked")), read_snoc(vs, w),
    Equal.trans(Http.Coding,
      Http.coding.of(String.eq(Http.coding.last(String.split(w, ','),
        Http.coding.final(vs, "")), "chunked")),
      Http.coding.of(String.eq(low, "chunked")),
      D.named(String.eq(low, "chunked")),
      Equal.cong(String, Http.Coding,
        s => Http.coding.of(String.eq(s, "chunked")),
        Http.coding.last(String.split(w, ','), Http.coding.final(vs, "")), low,
        e),
      of_named(String.eq(low, "chunked"))))

def Laws.only_item(ls, vs, p, x, q, ev, ep, ex, en, eq):
  +w = p ++ (x ++ q)
  %Equal.sym(List<&2, String>, Http.head.values(ls, "transfer-encoding"),
    List.append(&2, String, vs, [w]), ev)
    : {Http.coding.read(_) == D.named(String.eq(String.to_lower(x), "chunked"))
      : Http.Coding}
  item_read(vs, w, String.to_lower(x),
    last_padded(p, x, q, Http.coding.final(vs, ""),
      Equal.sym(Bool, True{}, D.blanks(p), ep),
      Equal.sym(Bool, True{}, D.item(x), ex), en,
      Equal.sym(Bool, True{}, D.blanks(q), eq)))

# a list with something after its last comma is read by that alone
law after_comma:
  for +v: String
  for +w: String
  for +sofar: String
  {Http.coding.last(String.split(v ++ SCon{',', w}, ','), sofar)
    == Http.coding.last(String.split(w, ','),
      Http.coding.last(String.split(v, ','), sofar)) : String}

def after_comma(v, w, sofar):
  +vs = String.split(v, ',')
  +ws = String.split(w, ',')
  Equal.trans(String,
    Http.coding.last(String.split(v ++ SCon{',', w}, ','), sofar),
    Http.coding.last(List.append(&2, String, vs, ws), sofar),
    Http.coding.last(ws, Http.coding.last(vs, sofar)),
    Equal.cong(List<&2, String>, String, r => Http.coding.last(r, sofar),
      String.split(v ++ SCon{',', w}, ','), List.append(&2, String, vs, ws),
      Trim.split_join(v, ',', w)),
    last_app(vs, ws, sofar))

def Laws.last_item(ls, vs, v, p, x, q, ev, ep, ex, en, eq):
  +w = p ++ (x ++ q)
  +whole = v ++ SCon{',', w}
  +sofar = Http.coding.final(vs, "")
  %Equal.sym(List<&2, String>, Http.head.values(ls, "transfer-encoding"),
    List.append(&2, String, vs, [whole]), ev)
    : {Http.coding.read(_) == D.named(String.eq(String.to_lower(x), "chunked"))
      : Http.Coding}
  item_read(vs, whole, String.to_lower(x),
    Equal.trans(String, Http.coding.last(String.split(whole, ','), sofar),
      Http.coding.last(String.split(w, ','),
        Http.coding.last(String.split(v, ','), sofar)), String.to_lower(x),
      after_comma(v, w, sofar),
      last_padded(p, x, q, Http.coding.last(String.split(v, ','), sofar),
        Equal.sym(Bool, True{}, D.blanks(p), ep),
        Equal.sym(Bool, True{}, D.item(x), ex), en,
        Equal.sym(Bool, True{}, D.blanks(q), eq))))

# blanks alone are an empty item
law last_blank:
  for +p: String
  for +sofar: String
  for +ep: {D.blanks(p) == True{} : Bool}
  {Http.coding.last(String.split(p, ','), sofar) == sofar : String}

def last_blank(p, sofar, ep):
  Equal.trans(String, Http.coding.last(String.split(p, ','), sofar),
    Http.coding.last([p], sofar), sofar,
    Equal.cong(List<&2, String>, String, r => Http.coding.last(r, sofar),
      String.split(p, ','), [p], Split.split_whole(p, ',', blanks_avoid(p, ep))),
    Equal.cong(String, String,
      s => Http.coding.step(String.is_empty(String.to_lower(s)),
        String.to_lower(s), sofar),
      Http.blanks.trim(p), "", Trim.trim_blanks(p, ep)))

def Laws.empty_item(ls, vs, v, p, ev, ep):
  +whole = v ++ SCon{',', p}
  +sofar = Http.coding.final(vs, "")
  +had = Http.coding.last(String.split(v, ','), sofar)
  +rd = String.eq(had, "chunked")
  %Equal.sym(List<&2, String>, Http.head.values(ls, "transfer-encoding"),
    List.append(&2, String, vs, [whole]), ev)
    : {Http.coding.read(_)
      == Http.coding.read(List.append(&2, String, vs, [v])) : Http.Coding}
  Equal.trans(Http.Coding,
    Http.coding.read(List.append(&2, String, vs, [whole])), D.named(rd),
    Http.coding.read(List.append(&2, String, vs, [v])),
    item_read(vs, whole, had,
      Equal.trans(String, Http.coding.last(String.split(whole, ','), sofar),
        Http.coding.last(String.split(p, ','), had), had,
        after_comma(v, p, sofar),
        last_blank(p, had, Equal.sym(Bool, True{}, D.blanks(p), ep)))),
    Equal.sym(Http.Coding,
      Http.coding.read(List.append(&2, String, vs, [v])), D.named(rd),
      item_read(vs, v, had, {==})))

def Laws.no_field(ls, e):
  %e : {D.present(Http.coding.read(_)) == False{} : Bool}
  {==}

law of_present:
  for b: Bool
  {D.present(Http.coding.of(b)) == True{} : Bool}

def of_present(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.some_field(ls, h, t, e):
  %e : {D.present(Http.coding.read(_)) == True{} : Bool}
  of_present(String.eq(Http.coding.final(h <> t, ""), "chunked"))

def Laws.value_trimmed(p, x, q, ep, ex, en, eq):
  Trim.value_item(p, x, q, Equal.sym(Bool, True{}, D.blanks(p), ep),
    Equal.sym(Bool, True{}, D.item(x), ex), en,
    Equal.sym(Bool, True{}, D.blanks(q), eq))
