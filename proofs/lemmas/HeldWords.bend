# arrays of words as data, which a proof may use more than once, and the
# octets read from them
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes

# an array of words
type Tree is Data:
  Leaf{word: U32}
  Node{xs: Tree, ys: Tree}

# the array it says
def held(tree: Tree) -> Array<U32>:
  match tree:
    case Leaf{word}:
      ALeaf{word}
    case Node{xs, ys}:
      ANode{held(xs), held(ys)}

# what was read
def got(pair: Array<U32> & U32) -> U32:
  (_, word) = pair
  word

# that some data says this array
def Held(words: Array<U32>) -> Type:
  &tree: Tree -> {held(tree) == words : Array<U32>}

# two halves that some data says
def is_held.node(-xs: Array<U32>, -ys: Array<U32>, hx: Held(xs), hy: Held(ys)) -> Held(ANode{xs, ys}):
  (tx, ex) = hx
  (ty, ey) = hy
  %ex : Held(ANode{_, ys})
  %ey : Held(ANode{held(tx), _})
  (Node{tx, ty}, {==})

# some data says every array
law is_held:
  for words: Array<U32>
  Held(words)

def is_held(words):
  match words:
    case ALeaf{+word}:
      (Leaf{word}, {==})
    case ANode{xs, ys}:
      is_held.node(xs, ys, is_held(xs), is_held(ys))

# reading from an array leaves it as it is, from a node of it
law get_same.go:
  for +tree: Tree
  for +size: U32
  for +at: U32
  for low: Bool
  {(held(tree), got(Array.get.go(U32, held(tree), size, at, low))) == Array.get.go(U32, held(tree), size, at, low) :
    Array<U32> & U32}

def get_same.go(tree, size, at, low):
  match tree low:
    case Leaf{_} _:
      {==}
    case Node{+xs, +ys} True{}:
      %get_same.go(xs, U32.shr(size), at, U32.is_lt(at, U32.shr(U32.shr(size)))) :
        {(ANode{held(xs), held(ys)}, got(Array.swap.lo(U32, held(ys), _))) == Array.swap.lo(U32, held(ys), _) :
          Array<U32> & U32}
      {==}
    case Node{+xs, +ys} False{}:
      %get_same.go(ys, U32.shr(size), U32.sub(at, U32.shr(size)),
        U32.is_lt(U32.sub(at, U32.shr(size)), U32.shr(U32.shr(size)))) :
        {(ANode{held(xs), held(ys)}, got(Array.swap.hi(U32, held(xs), _))) == Array.swap.hi(U32, held(xs), _) :
          Array<U32> & U32}
      {==}

# so does counting its words
law size_same:
  for +tree: Tree
  {(held(tree), got(Array.size(U32, held(tree)))) == Array.size(U32, held(tree)) : Array<U32> & U32}

def size_same(tree):
  match tree:
    case Leaf{_}:
      {==}
    case Node{+xs, +ys}:
      %size_same(xs) :
        {(ANode{held(xs), held(ys)}, got(Array.size.node(U32, held(ys), _))) == Array.size.node(U32, held(ys), _) :
          Array<U32> & U32}
      {==}

# reading from an array leaves it as it is
law get_same:
  for +tree: Tree
  for +at: U32
  {(held(tree), got(Array.get(U32, held(tree), at))) == Array.get(U32, held(tree), at) : Array<U32> & U32}

def get_same(tree, at):
  %size_same(tree) :
    {(held(tree), got(Array.get.at(U32, at, _))) == Array.get.at(U32, at, _) : Array<U32> & U32}
  +size = got(Array.size(U32, held(tree)))
  +low = U32.and(at, U32.sub(size, 1))
  get_same.go(tree, size, low, U32.is_lt(low, U32.shr(size)))

# the octet at a place
def octet(tree: Tree, +at: U32) -> U32:
  got(Bytes.peek(held(tree), at))

# reading an octet leaves the array as it is
law peek_same:
  for +tree: Tree
  for +at: U32
  {(held(tree), octet(tree, at)) == Bytes.peek(held(tree), at) : Array<U32> & U32}

def peek_same(tree, at):
  %get_same(tree, U32.shrn(at, 2n)) :
    {(held(tree), got(Bytes.peek.of(Bytes.shift(at), _))) == Bytes.peek.of(Bytes.shift(at), _) :
      Array<U32> & U32}
  {==}
