# proofs of laws/TargetSplitsAtQuery.bend
import Base
import ../src/qs.bend as Qs
import ../laws/TargetSplitsAtQuery.bend as Laws
import ../laws/defs/CharacterAbsent.bend as D1
import ./lemmas/BaseEqualities.bend as M1

# a text that holds no `?` does not start with one
law target_head:
  for +h: Char
  for +t: String
  for +e: {D1.avoids(SCon{h, t}, '?') == True{} : Bool}
  {False{} == Char.is_eq(h, '?') : Bool}

def target_head(h, t, e):
  Equal.sym(Bool, Char.is_eq(h, '?'), False{},
    M1.eq.not.true(Char.is_eq(h, '?'),
      M1.eq.and.left(Bool.not(Char.is_eq(h, '?')), D1.avoids(t, '?'), e)))

# nor does what follows its first character hold one
law target_tail:
  for +h: Char
  for +t: String
  for +e: {D1.avoids(SCon{h, t}, '?') == True{} : Bool}
  {D1.avoids(t, '?') == True{} : Bool}

def target_tail(h, t, e):
  M1.eq.and.right(Bool.not(Char.is_eq(h, '?')), D1.avoids(t, '?'), e)

def Laws.target_path_cut(path, query, e):
  match path:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %target_head(h, t, e)
        : {Qs.target.path.at(_, h,
            _u => Qs.target.path(String.append(t, SCon{'?', query})))
          == SCon{h, t} : String}
      Equal.cong(String, String, xx => SCon{h, xx},
        Qs.target.path(String.append(t, SCon{'?', query})), t,
        Laws.target_path_cut(t, query, target_tail(h, t, e)))

def Laws.target_query_cut(path, query, e):
  match path:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %target_head(h, t, e)
        : {Qs.target.query.at(_, String.append(t, SCon{'?', query}),
            _u => Qs.target.query(String.append(t, SCon{'?', query})))
          == query : String}
      Laws.target_query_cut(t, query, target_tail(h, t, e))

def Laws.target_path_whole(path, e):
  match path:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %target_head(h, t, e)
        : {Qs.target.path.at(_, h, _u => Qs.target.path(t)) == SCon{h, t}
          : String}
      Equal.cong(String, String, xx => SCon{h, xx}, Qs.target.path(t), t,
        Laws.target_path_whole(t, target_tail(h, t, e)))

def Laws.target_query_none(path, e):
  match path:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %target_head(h, t, e)
        : {Qs.target.query.at(_, t, _u => Qs.target.query(t)) == "" : String}
      Laws.target_query_none(t, target_tail(h, t, e))
