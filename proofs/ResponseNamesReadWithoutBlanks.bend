# proofs of laws/ResponseNamesReadWithoutBlanks.bend
import Base
import ../src/http.bend as Http
import ../laws/ResponseNamesReadWithoutBlanks.bend as Laws
import ../laws/defs/CharacterAbsent.bend as D1
import ../laws/defs/LastCoding.bend as D
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/EqualMeansOne.bend as One
import ./lemmas/TrimmedBlanks.bend as Trim
import ../laws/defs/SpacedNames.bend as Spaced
import ./lemmas/LoopsAreWalks.bend as Loops

# a blank is no colon
law blank_colon:
  for +h: Char
  for k: Bool
  for ek: {k == Char.is_eq(h, ':') : Bool}
  for +eh: {D.blank(h) == True{} : Bool}
  {k == False{} : Bool}

def blank_colon(h, k, ek, eh):
  match k:
    case False{}:
      {==}
    case True{}:
      M1.eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.trans(Bool, False{}, D.blank(h), True{},
          Equal.cong(Char, Bool, x => D.blank(x), ':', h,
            Equal.sym(Char, h, ':', One.char_eq_true(h, ':',
              Equal.sym(Bool, True{}, Char.is_eq(h, ':'), ek)))), eh))

# whatever is held, blanks up to the colon go
law pad_goes:
  for pad: String
  for +value: String
  for +held: String
  for +ep: {D.blanks(pad) == True{} : Bool}
  {Http.name.tight(pad ++ SCon{':', value}, held) == SCon{':', value} : String}

def pad_goes(pad, value, held, ep):
  match pad:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      +rest = t ++ SCon{':', value}
      +eh = M1.eq.and.left(D.blank(h), D.blanks(t), ep)
      %Equal.sym(Bool, Char.is_eq(h, ':'), False{},
        blank_colon(h, Char.is_eq(h, ':'), {==}, eh))
        : {Http.name.tight.step(_, Http.blank(h), h, rest, held,
          r => Http.name.tight(rest, r)) == SCon{':', value} : String}
      %Equal.sym(Bool, D.blank(h), True{}, eh)
        : {Http.name.tight.step(False{}, _, h, rest, held,
          r => Http.name.tight(rest, r)) == SCon{':', value} : String}
      pad_goes(t, value, held ++ SCon{h, ""},
        M1.eq.and.right(D.blank(h), D.blanks(t), ep))

law name_go:
  for name: String
  for +pad: String
  for +value: String
  for +en: {D.item(name) == True{} : Bool}
  for +ec: {D1.avoids(name, ':') == True{} : Bool}
  for +ep: {D.blanks(pad) == True{} : Bool}
  {Http.name.tight(name ++ (pad ++ SCon{':', value}), "")
    == name ++ SCon{':', value} : String}

def name_go(name, pad, value, en, ec, ep):
  match name:
    case SNil{}:
      pad_goes(pad, value, "", ep)
    case SCon{+h, +t}:
      +rest = t ++ (pad ++ SCon{':', value})
      +other = Bool.or(Char.is_eq(h, ','), Char.is_eq(h, '\r'))
      +here = Bool.not(Bool.or(D.blank(h), other))
      %Equal.sym(Bool, Char.is_eq(h, ':'), False{},
        M1.eq.not.true(Char.is_eq(h, ':'),
          M1.eq.and.left(Bool.not(Char.is_eq(h, ':')), D1.avoids(t, ':'), ec)))
        : {Http.name.tight.step(_, Http.blank(h), h, rest, "",
          r => Http.name.tight(rest, r)) == SCon{h, t ++ SCon{':', value}}
          : String}
      %Equal.sym(Bool, D.blank(h), False{}, Trim.not_or(D.blank(h), other,
        M1.eq.and.left(here, D.item(t), en)))
        : {Http.name.tight.step(False{}, _, h, rest, "",
          r => Http.name.tight(rest, r)) == SCon{h, t ++ SCon{':', value}}
          : String}
      Equal.cong(String, String, s => SCon{h, s},
        Http.name.tight(rest, ""), t ++ SCon{':', value},
        name_go(t, pad, value, M1.eq.and.right(here, D.item(t), en),
          M1.eq.and.right(Bool.not(Char.is_eq(h, ':')), D1.avoids(t, ':'), ec),
          ep))

def Laws.name_tight(name, pad, value, en, ec, ep):
  name_go(name, pad, value, Equal.sym(Bool, True{}, D.item(name), en),
    Equal.sym(Bool, True{}, D1.avoids(name, ':'), ec),
    Equal.sym(Bool, True{}, D.blanks(pad), ep))

# --- a line with no blank before its colon ---

law app_assoc:
  for x: String
  for +y: String
  for +z: String
  {(x ++ y) ++ z == x ++ (y ++ z) : String}

def app_assoc(x, y, z):
  match x:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, r => SCon{h, r}, (t ++ y) ++ z, t ++ (y ++ z),
        app_assoc(t, y, z))

law snoc_some:
  for held: String
  for +h: Char
  {String.is_empty(held ++ SCon{h, ""}) == False{} : Bool}

def snoc_some(held, h):
  match held:
    case SNil{}:
      {==}
    case SCon{a, b}:
      {==}

# nothing is held when the character before was no blank
law held_none:
  for held: String
  for e: {False{} == Bool.not(String.is_empty(held)) : Bool}
  {held == "" : String}

def held_none(held, e):
  match held:
    case SNil{}:
      {==}
    case SCon{+a, +b}:
      M1.eq.bit.absurd(&2, {SCon{a, b} == "" : String}, e)

law kept_step:
  for +h: Char
  for +t: String
  for +held: String
  for colon: Bool
  for blank: Bool
  for e: {False{} == Spaced.name.spaced.step(colon,
    Bool.not(String.is_empty(held)), _u => Spaced.name.spaced(t, blank)) : Bool}
  for ih: @r: String ->
    @e2: {False{} == Spaced.name.spaced(t, Bool.not(String.is_empty(r))) : Bool}
      -> {Http.name.tight(t, r) == r ++ t : String}
  {Http.name.tight.step(colon, blank, h, t, held, r => Http.name.tight(t, r))
    == held ++ SCon{h, t} : String}

def kept_step(h, t, held, colon, blank, e, ih):
  match colon:
    case True{}:
      %Equal.sym(String, held, "", held_none(held, e))
        : {SCon{h, t} == _ ++ SCon{h, t} : String}
      {==}
    case False{}:
      match blank:
        case True{}:
          Equal.trans(String, Http.name.tight(t, held ++ SCon{h, ""}),
            (held ++ SCon{h, ""}) ++ t, held ++ SCon{h, t},
            ih(held ++ SCon{h, ""})(Equal.trans(Bool, False{},
              Spaced.name.spaced(t, True{}),
              Spaced.name.spaced(t,
                Bool.not(String.is_empty(held ++ SCon{h, ""}))), e,
              Equal.cong(Bool, Bool, b => Spaced.name.spaced(t, Bool.not(b)),
                False{}, String.is_empty(held ++ SCon{h, ""}),
                Equal.sym(Bool, String.is_empty(held ++ SCon{h, ""}), False{},
                  snoc_some(held, h))))),
            app_assoc(held, SCon{h, ""}, t))
        case False{}:
          Equal.cong(String, String, s => held ++ SCon{h, s},
            Http.name.tight(t, ""), t, ih("")(e))

law kept_go:
  for line: String
  for +held: String
  for e: {False{} == Spaced.name.spaced(line, Bool.not(String.is_empty(held)))
    : Bool}
  {Http.name.tight(line, held) == held ++ line : String}

def kept_go(line, held, e):
  match line:
    case SNil{}:
      Equal.sym(String, held ++ "", held, Trim.app_nil(held))
    case SCon{+h, +t}:
      kept_step(h, t, held, Char.is_eq(h, ':'), Http.blank(h), e,
        r => e2 => kept_go(t, r, e2))

def Laws.name_kept(line, e):
  kept_go(line, "", e)

# --- the lines ---

def Laws.status_line(before, start, ls, e):
  %e : {Http.head.tight(_) == start <> Http.lines.tight(ls)
    : List<&2, String>}
  {==}

def Laws.each_line(a, h, b):
  match a:
    case []:
      %Equal.sym(String, Http.name.trim(h, "", ""), Http.name.tight(h, ""),
          Loops.trim(h))
        : {_ <> Http.lines.tight(b)
          == Http.name.tight(h, "") <> Http.lines.tight(b) : List<&2, String>}
      {==}
    case +x <> +t:
      %Equal.sym(String, Http.name.trim(x, "", ""), Http.name.tight(x, ""),
          Loops.trim(x))
        : {_ <> Http.lines.tight(List.append(&2, String, t, h <> b))
          == _ <> List.append(&2, String, Http.lines.tight(t),
            Http.name.tight(h, "") <> Http.lines.tight(b))
          : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>,
        r => Http.name.tight(x, "") <> r,
        Http.lines.tight(List.append(&2, String, t, h <> b)),
        List.append(&2, String, Http.lines.tight(t),
          Http.name.tight(h, "") <> Http.lines.tight(b)),
        Laws.each_line(t, h, b))
