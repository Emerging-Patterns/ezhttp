# Some walks over a request held a call for every character or every chunk
# they passed, and a JavaScript build runs out of stack some thousands of
# calls in: the server ended. Each is now a loop, and gives what the walk it
# stands for gives, for every text.
import Base
import ../src/http.bend as Http

# LAW: a text divided at the first hit of a pattern is what the walk gives
law divide_is_the_walk:
  for s: String
  for +pat: String
  {Http.divide(s, pat) == Http.divide.go(s, pat, String.length(pat))
    : Http.Cut}

# LAW: the text before the first of a character is the first piece of its
# split there
law upto_is_the_first_piece:
  for s: String
  for +sep: Char
  {Http.upto.loop(s, sep, "") == Http.first(String.split(s, sep)) : String}

# LAW: a chunked body is put together as `chunks` puts it
law dechunk_is_the_join:
  for +s: String
  {Http.dechunk(s)
    == Http.chunks(String.length(s), Http.divide(s, "\r\n")) : String}
