# proofs of laws/HeldBodyIsItsText.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../src/held.bend as Held
import ../src/qs.bend as Qs
import ../laws/HeldBodyIsItsText.bend as Laws
import ./lemmas/BaseEqualities.bend as M1
import ./lemmas/PlainText.bend as Plain
import ./lemmas/HeldWords.bend as M2

law decoded_same:
  for +s: String
  for ascii: Bool
  for h: {Plain.plain(s) == ascii : Bool}
  {Held.held.decoded(s, ascii) == Qs.octets.text(s) : String}

def decoded_same(s, ascii, h):
  match ascii:
    case False{}:
      {==}
    case True{}:
      Equal.sym(String, Qs.octets.text(s), s, Plain.go(s, "", h))

# --- the octets one after another, from the last ---

law chars_same:
  for +tree: M2.Tree
  for n: Nat
  for +i: U32
  for +acc: String
  {Held.held.chars(n, (M2.held(tree), M2.octet(tree, i)), i, acc, Plain.plain(acc))
    == (M2.held(tree), (Bytes.to.go(n, (M2.held(tree), M2.octet(tree, i)), i,
      acc), Plain.plain(Bytes.to.go(n, (M2.held(tree), M2.octet(tree, i)), i, acc))))
    : Array<U32> & (String & Bool)}

def chars_same(tree, n, i, acc):
  match n:
    case 0n:
      {==}
    case 1n+n:
      %M2.peek_same(tree, U32.sub(i, 1)) :
        {Held.held.chars(n, _, U32.sub(i, 1), SCon{Chr{M2.octet(tree, i)}, acc},
          Plain.plain(SCon{Chr{M2.octet(tree, i)}, acc}))
          == (M2.held(tree), (Bytes.to.go(n, _, U32.sub(i, 1),
            SCon{Chr{M2.octet(tree, i)}, acc}), Plain.plain(Bytes.to.go(n, _,
              U32.sub(i, 1), SCon{Chr{M2.octet(tree, i)}, acc}))))
          : Array<U32> & (String & Bool)}
      chars_same(tree, n, U32.sub(i, 1), SCon{Chr{M2.octet(tree, i)}, acc})

# of an array that some data says
law text_same:
  for +len: U32
  for -words: Array<U32>
  for held: M2.Held(words)
  {Held.held.text(Bytes.Bytes{len, words}) == (Bytes.Bytes{len, words},
    Qs.octets.text(Bytes.to_string(Bytes.Bytes{len, words})))
    : Bytes.Bytes & String}

def text_same(len, words, held):
  (+tree, same) = held
  +i = U32.sub(len, 1)
  +n = U32.to_nat(len)
  %same : {Held.held.text(Bytes.Bytes{len, _}) == (Bytes.Bytes{len, _},
    Qs.octets.text(Bytes.to_string(Bytes.Bytes{len, _})))
    : Bytes.Bytes & String}
  %M2.peek_same(tree, i) :
    {Held.held.text.of(len, Held.held.chars(n, _, i, "", True{}))
      == (Bytes.Bytes{len, M2.held(tree)}, Qs.octets.text(Bytes.to.go(n, _, i,
        ""))) : Bytes.Bytes & String}
  +s = Bytes.to.go(n, (M2.held(tree), M2.octet(tree, i)), i, "")
  %Equal.sym(Array<U32> & (String & Bool),
    Held.held.chars(n, (M2.held(tree), M2.octet(tree, i)), i, "", True{}),
    (M2.held(tree), (s, Plain.plain(s))), chars_same(tree, n, i, "")) :
    {Held.held.text.of(len, _) == (Bytes.Bytes{len, M2.held(tree)},
      Qs.octets.text(s)) : Bytes.Bytes & String}
  %decoded_same(s, Plain.plain(s), {==}) :
    {(Bytes.Bytes{len, M2.held(tree)}, Held.held.decoded(s, Plain.plain(s)))
      == (Bytes.Bytes{len, M2.held(tree)}, _) : Bytes.Bytes & String}
  {==}

def Laws.held_text(body):
  match body:
    case Bytes.Bytes{+len, words}:
      text_same(len, words, M2.is_held(words))
