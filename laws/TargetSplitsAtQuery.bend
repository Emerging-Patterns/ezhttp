# A request target in origin-form is a path, then a `?` and a query when it
# has one (RFC 9112 §3.2.1, RFC 3986 §3.4). `target.path` is what comes
# before the first `?` and `target.query` what comes after it, a later `?`
# included; with no `?` the target is all path and the query is empty. Both
# are the target's own characters: nothing is percent-decoded.
#
# Every text either holds no `?` or is a text that holds none, a `?` and a
# rest, so these laws say what both functions give for every target.
import Base
import ../src/qs.bend as Qs
import ./defs/CharacterAbsent.bend as D1

# LAW: the path is what comes before the first `?`
law target_path_cut:
  for +path: String
  for +query: String
  for +e: {D1.avoids(path, '?') == True{} : Bool}
  {Qs.target.path(String.append(path, SCon{'?', query})) == path : String}

# LAW: the query is all that comes after the first `?`
law target_query_cut:
  for +path: String
  for +query: String
  for +e: {D1.avoids(path, '?') == True{} : Bool}
  {Qs.target.query(String.append(path, SCon{'?', query})) == query
    : String}

# LAW: a target with no `?` is all path
law target_path_whole:
  for +path: String
  for +e: {D1.avoids(path, '?') == True{} : Bool}
  {Qs.target.path(path) == path : String}

# LAW: a target with no `?` has an empty query
law target_query_none:
  for +path: String
  for +e: {D1.avoids(path, '?') == True{} : Bool}
  {Qs.target.query(path) == "" : String}
