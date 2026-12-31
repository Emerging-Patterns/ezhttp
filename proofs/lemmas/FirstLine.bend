# step.method.first is the first of a text's lines
import Base
import ../../src/http.bend as Http
import ../../src/step.bend as Step

# LAW: the first of the pieces of a text with a character put in the first of
# them starts with that character
law push:
  for c: Char
  for ps: List<&2, String>
  {Http.first(String.split.push(c, ps)) == SCon{c, Http.first(ps)} : String}

def push(c, ps):
  match ps:
    case Nil{}:
      {==}
    case Con{_h, _t}:
      {==}

# LAW: a character that ends no line stands in front of the rest of the line
law step:
  for cut: Bool
  for +c: Char
  for +before: String
  for +t: String
  for rest: String -> String
  for ih: @+b: String ->
    {rest(b) == Http.rev.onto(b, Http.first(String.split(t, '\n'))) : String}
  {Step.step.method.on(cut, c, before, rest)
    == Http.rev.onto(before,
      Http.first(String.split.fin(c, String.split(t, '\n'), cut))) : String}

def step(cut, c, before, t, rest, ih):
  match cut:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(String, Http.first(String.split.push(c,
          String.split(t, '\n'))),
        SCon{c, Http.first(String.split(t, '\n'))},
        push(c, String.split(t, '\n')))
        : {rest(SCon{c, before}) == Http.rev.onto(before, _) : String}
      ih(SCon{c, before})

# LAW: the walk is the first of the lines, behind what has been passed
law first_line:
  for s: String
  for +before: String
  {Step.step.method.first(s, before)
    == Http.rev.onto(before, Http.first(String.split(s, '\n'))) : String}

def first_line(s, before):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      step(Char.is_eq(c, '\n'), c, before, t,
        b => Step.step.method.first(t, b), +b => first_line(t, b))
