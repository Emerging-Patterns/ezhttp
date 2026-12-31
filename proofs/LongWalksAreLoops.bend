# proofs of laws/LongWalksAreLoops.bend
import Base
import ../src/http.bend as Http
import ../laws/LongWalksAreLoops.bend as Laws
import ./lemmas/LoopsAreWalks.bend as L

def Laws.divide_is_the_walk(s, pat):
  L.divide(s, pat)

def Laws.upto_is_the_first_piece(s, sep):
  L.upto(s, sep)

def Laws.dechunk_is_the_join(s):
  L.dechunk(s)

def Laws.trim_is_the_tight_name(line):
  L.trim(line)

def Laws.trim_is_the_chop(text):
  L.chop(text)
