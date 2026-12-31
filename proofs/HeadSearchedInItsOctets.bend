# proofs of laws/HeadSearchedInItsOctets.bend
import Base
import ./lemmas/LoopsAreWalks.bend as L
import ../src/expect.bend as Expect
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../laws/HeadSearchedInItsOctets.bend as Laws
import ./HeadInPiecesSearchedOnce.bend as P
import ./lemmas/BaseEqualities.bend as M1

# three characters before a text stay before what is put after them
law assoc:
  for t: String
  for +x: Char
  for +y: Char
  for +z: Char
  for +r: String
  {(t ++ SCon{x, SCon{y, SCon{z, ""}}}) ++ r
    == t ++ SCon{x, SCon{y, SCon{z, r}}} : String}

def assoc(t, x, y, z, r):
  match t:
    case SNil{}:
      {==}
    case SCon{h, u}:
      Equal.cong(String, String, s => SCon{h, s},
        (u ++ SCon{x, SCon{y, SCon{z, ""}}}) ++ r,
        u ++ SCon{x, SCon{y, SCon{z, r}}}, assoc(u, x, y, z, r))

# a character and a text with three more at its end are four or more
law four:
  for t: String
  for +x: Char
  for +y: Char
  for +z: Char
  {False{} == Nat.is_lt(1n+String.length(t ++ SCon{x, SCon{y, SCon{z, ""}}}),
    4n) : Bool}

def four(t, x, y, z):
  match t:
    case SNil{}:
      {==}
    case SCon{a, u}:
      match u:
        case SNil{}:
          {==}
        case SCon{b, v}:
          match v:
            case SNil{}:
              {==}
            case SCon{c, w}:
              match w:
                case SNil{}:
                  {==}
                case SCon{d, q}:
                  {==}

# no blank line across the end of one text and the start of the next, and none
# in the next: none in the two together
law seam:
  for s: String
  for +x: Char
  for +y: Char
  for +z: Char
  for +r: String
  for +across: {Http.NoCut{}
    == Http.divide(s ++ SCon{x, SCon{y, SCon{z, ""}}}, "\r\n\r\n") : Http.Cut}
  for +own: {Http.NoCut{}
    == Http.divide(SCon{x, SCon{y, SCon{z, r}}}, "\r\n\r\n") : Http.Cut}
  {Http.NoCut{}
    == Http.divide(s ++ SCon{x, SCon{y, SCon{z, r}}}, "\r\n\r\n") : Http.Cut}

def seam(s, x, y, z, r, across, own):
  match s:
    case SNil{}:
      own
    case SCon{+h, +t}:
      +near = {t ++ SCon{x, SCon{y, SCon{z, ""}}} : String}
      %assoc(t, x, y, z, r)
        : {Http.NoCut{} == Http.divide(SCon{h, _}, "\r\n\r\n") : Http.Cut}
      P.passed(h, near, r, String.starts_with(SCon{h, near}, "\r\n\r\n"),
        {==}, four(t, x, y, z),
        Equal.trans(Http.Cut, Http.NoCut{},
          Http.divide(SCon{h, near}, "\r\n\r\n"),
          Http.divide.go(SCon{h, near}, "\r\n\r\n", 4n), across,
          L.divide(SCon{h, near}, "\r\n\r\n")),
        e => Equal.trans(Http.Cut, Http.NoCut{},
          Http.divide(t ++ SCon{x, SCon{y, SCon{z, r}}}, "\r\n\r\n"),
          Http.divide(near ++ r, "\r\n\r\n"),
          seam(t, x, y, z, r, e, own),
          Equal.cong(String, Http.Cut, w => Http.divide(w, "\r\n\r\n"),
            t ++ SCon{x, SCon{y, SCon{z, r}}}, near ++ r,
            Equal.sym(String, near ++ r, t ++ SCon{x, SCon{y, SCon{z, r}}},
              assoc(t, x, y, z, r)))))

# none of a text's characters is no text
law none_taken:
  for r: String
  {String.take(r, 0n) == "" : String}

def none_taken(r):
  match r:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

# the same of any next text, by its first 3 characters
law seam_any:
  for +s: String
  for b: String
  for +across: {Http.NoCut{}
    == Http.divide(s ++ String.take(b, 3n), "\r\n\r\n") : Http.Cut}
  for +own: {Http.NoCut{} == Http.divide(b, "\r\n\r\n") : Http.Cut}
  {Http.NoCut{} == Http.divide(s ++ b, "\r\n\r\n") : Http.Cut}

def seam_any(s, b, across, own):
  match b:
    case SNil{}:
      across
    case SCon{+x, +t}:
      match t:
        case SNil{}:
          across
        case SCon{+y, +u}:
          match u:
            case SNil{}:
              across
            case SCon{+z, +r}:
              seam(s, x, y, z, r, Equal.trans(Http.Cut, Http.NoCut{},
                Http.divide(s ++ SCon{x, SCon{y, SCon{z, String.take(r, 0n)}}},
                  "\r\n\r\n"),
                Http.divide(s ++ SCon{x, SCon{y, SCon{z, ""}}}, "\r\n\r\n"),
                across, Equal.cong(String, Http.Cut, w =>
                  Http.divide(s ++ SCon{x, SCon{y, SCon{z, w}}}, "\r\n\r\n"),
                  String.take(r, 0n), "", none_taken(r))), own)

# the end of a text with three characters or more after another is its end
law end_after:
  for a: String
  for +x: Char
  for +y: Char
  for +z: Char
  for +r: String
  {Step.step.tail(a ++ SCon{x, SCon{y, SCon{z, r}}})
    == Step.step.tail(SCon{x, SCon{y, SCon{z, r}}}) : String}

def end_after(a, x, y, z, r):
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      match t:
        case SNil{}:
          P.tail_step(h, x, y, z, r)
        case SCon{+i, +u}:
          match u:
            case SNil{}:
              Equal.trans(String, Step.step.tail(SCon{h, SCon{i, SCon{x, SCon{y, SCon{z, r}}}}}),
                Step.step.tail(SCon{i, SCon{x, SCon{y, SCon{z, r}}}}), Step.step.tail(SCon{x, SCon{y, SCon{z, r}}}),
                P.tail_step(h, i, x, y, SCon{z, r}),
                end_after(t, x, y, z, r))
            case SCon{+j, +v}:
              match v:
                case SNil{}:
                  Equal.trans(String,
                    Step.step.tail(SCon{h, SCon{i, SCon{j, SCon{x, SCon{y, SCon{z, r}}}}}}),
                    Step.step.tail(SCon{i, SCon{j, SCon{x, SCon{y, SCon{z, r}}}}}), Step.step.tail(SCon{x,
                      SCon{y, SCon{z, r}}}),
                    P.tail_step(h, i, j, x, SCon{y, SCon{z, r}}),
                    end_after(t, x, y, z, r))
                case SCon{+k, +w}:
                  Equal.trans(String,
                    Step.step.tail(SCon{h, SCon{i, SCon{j, SCon{k, w ++ SCon{x, SCon{y, SCon{z, r}}}}}}}),
                    Step.step.tail(SCon{i, SCon{j, SCon{k, w ++ SCon{x, SCon{y, SCon{z, r}}}}}}),
                    Step.step.tail(SCon{x, SCon{y, SCon{z, r}}}),
                    P.tail_step(h, i, j, k, w ++ SCon{x, SCon{y, SCon{z, r}}}),
                    end_after(t, x, y, z, r))

# a text's end put after another ends as the text does
law after_end:
  for r: String
  for +a: String
  for +x: Char
  for +y: Char
  for +z: Char
  {Step.step.tail(a ++ Step.step.tail(SCon{x, SCon{y, SCon{z, r}}}))
    == Step.step.tail(SCon{x, SCon{y, SCon{z, r}}}) : String}

def after_end(r, a, x, y, z):
  match r:
    case SNil{}:
      end_after(a, x, y, z, "")
    case SCon{+w, +q}:
      %Equal.sym(String, Step.step.tail(SCon{x, SCon{y, SCon{z, SCon{w, q}}}}),
        Step.step.tail(SCon{y, SCon{z, SCon{w, q}}}),
        P.tail_step(x, y, z, w, q))
        : {Step.step.tail(a ++ _) == _ : String}
      after_end(q, a, y, z, w)

# the end of two texts is that of the first and the end of the second
law ends:
  for +a: String
  for b: String
  {Step.step.tail(a ++ b) == Step.step.tail(a ++ Step.step.tail(b)) : String}

def ends(a, b):
  match b:
    case SNil{}:
      {==}
    case SCon{+x, +t}:
      match t:
        case SNil{}:
          {==}
        case SCon{+y, +u}:
          match u:
            case SNil{}:
              {==}
            case SCon{+z, +r}:
              +c = {SCon{x, SCon{y, SCon{z, r}}} : String}
              Equal.trans(String, Step.step.tail(a ++ c), Step.step.tail(c),
                Step.step.tail(a ++ Step.step.tail(c)),
                end_after(a, x, y, z, r),
                Equal.sym(String, Step.step.tail(a ++ Step.step.tail(c)),
                  Step.step.tail(c), after_end(r, a, x, y, z)))

def Laws.open_kept(tail, text, most):
  Equal.cong(String, Step.Stand, x => Step.Unended{x, most},
    Step.step.tail(tail ++ text), Step.step.tail(tail ++ Step.step.tail(text)),
    ends(tail, text))

def Laws.open_quiet(tail, text, most, octets, own, quiet):
  +small = Nat.is_lt(octets, 65536n)
  +near = Step.step.unbroken(Http.divide(tail ++ String.take(text, 3n),
    "\r\n\r\n"))
  +both = {Equal.sym(Bool, True{}, Bool.and(small, near), quiet)
    : {Bool.and(small, near) == True{} : Bool}}
  +across = P.unbroken_is(Http.divide(tail ++ String.take(text, 3n),
    "\r\n\r\n"), Equal.sym(Bool, near, True{},
    M1.eq.and.right(small, near, both)))
  +none = seam_any(tail, text, across, own)
  %Equal.sym(Bool, small, True{}, M1.eq.and.left(small, near, both))
    : {True{} == Bool.and(_, Step.step.unbroken(
      Http.divide(tail ++ text, "\r\n\r\n"))) : Bool}
  %none : {True{} == Step.step.unbroken(_) : Bool}
  {==}

def Laws.first_open(raw, most, octets, open, small):
  %open : {Step.step.stand(Step.Reading{
      Step.step.wait.at(raw, Http.ask.open(_)),
      Step.step.gate.of(most, raw, octets,
        Step.step.wait.at(raw, Http.ask.open(_))), most})
    == Step.Unended{Step.step.tail(raw), most} : Step.Stand}
  %small : {Step.step.stand(Step.Reading{Step.Head{raw},
      Step.step.gate.head(_), most})
    == Step.Unended{Step.step.tail(raw), most} : Step.Stand}
  {==}

def Laws.first_unasked(raw, open):
  %open : {Expect.expect.cut(Http.ask.open(_)) == False{} : Bool}
  {==}

def Laws.past_refused(most, raw, before, after, cut, past):
  %cut : {Step.step.over.cut(most, raw, _) == Some{431} : Maybe<&2, U32>}
  %past : {Step.step.over.ended(most, _, before, after) == Some{431}
    : Maybe<&2, U32>}
  {==}
