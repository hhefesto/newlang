import Base

# The words newtel's laws are said in: the data, the core every program is
# a term of, what a term answers, and what a run of it costs. Everything
# here is a plain function, written to be read and never to be fast. None
# of it is syntax, and none of it is an implementation.

# Data
# ----

# Data is one atom and one pair. A program's input, its answer and its
# state are data, and nothing else is.
type D is Data:
  Atom{}
  Pair{a: D, b: D}

def left(d: D) -> D:
  match d:
    case Atom{}:
      Atom{}
    case Pair{a, b}:
      a

def right(d: D) -> D:
  match d:
    case Atom{}:
      Atom{}
    case Pair{a, b}:
      b

# x where c is a pair, y where it is the atom. A pair is true, the atom is
# false.
def pick(-A: Data, c: D, x: A, y: A) -> A:
  match c:
    case Atom{}:
      y
    case Pair{a, b}:
      x

def choose(-A: Data, c: Bool, x: A, y: A) -> A:
  match c:
    case True{}:
      x
    case False{}:
      y

def truth(c: Bool) -> D:
  match c:
    case True{}:
      Pair{Atom{}, Atom{}}
    case False{}:
      Atom{}

def yes(d: D) -> Bool:
  match d:
    case Atom{}:
      False{}
    case Pair{a, b}:
      True{}

# The number n is the atom under n pairs, each with the atom on its left:
# 0 is the atom, n + 1 is (0, n). A list is the atom, or (first, rest). So
# the number n is also the list of n atoms.
def nat(n: Nat) -> D:
  match n:
    case 0n:
      Atom{}
    case 1n+p:
      Pair{Atom{}, nat(p)}

# Any datum read as a number: the length of its right spine. Of a number,
# that number; of a list, how many it holds.
def num(d: D) -> Nat:
  match d:
    case Atom{}:
      0n
    case Pair{a, b}:
      1n+num(b)

# Is d a number: is every left along its right spine the atom?
def numeral(d: D) -> Bool:
  match d:
    case Atom{}:
      True{}
    case Pair{a, b}:
      match a:
        case Atom{}:
          numeral(b)
        case Pair{x, y}:
          False{}

# The two sizes of a datum. Its nodes are its pairs, all of them. Its cells
# are what it takes to hold: the atom none, a number one whatever its
# value, any other pair one and the cells of its halves. The number ten
# million has ten million nodes and one cell.
def nodes(d: D) -> Nat:
  match d:
    case Atom{}:
      0n
    case Pair{a, b}:
      1n+Nat.add(nodes(a), nodes(b))

def cells(+d: D) -> Nat:
  match d:
    case Atom{}:
      0n
    case Pair{a, b}:
      choose(Nat, numeral(d), 1n, 1n+Nat.add(cells(a), cells(b)))

# The binary digits of n: 0 has none, 1 has one, 5 has three.
def half(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      match p:
        case 0n:
          0n
        case 1n+q:
          1n+half(q)

def bits.go(f: Nat, n: Nat) -> Nat:
  match f n:
    case 0n _:
      0n
    case 1n+g 0n:
      0n
    case 1n+g 1n+m:
      1n+bits.go(g, half(1n+m))

def bits(+n: Nat) -> Nat:
  bits.go(n, n)

# The core
# --------

# Arithmetic and the sizes. Each reads its datum as numbers (num) and
# answers a number, or two. The first six read a pair (x, y):
#   Add    x + y
#   Sub    x - y, and 0 where y is the larger
#   Mul    x * y
#   Div    (x / y, x mod y); (0, x) where y is 0
#   Lt     1 where x < y, else 0
#   Eq     1 where x = y, else 0
# The last three read the whole datum d:
#   Bits   the binary digits of num(d)
#   Nodes  its nodes
#   Cells  its cells
type Op is Data:
  Add{}
  Sub{}
  Mul{}
  Div{}
  Lt{}
  Eq{}
  Bits{}
  Nodes{}
  Cells{}

# A term: a function from one datum to one datum. On a datum d:
#   Same          d
#   Drop          the atom
#   Left, Right   a and b of (a, b); the atom of the atom
#   Both{p, q}    (p d, q d): the halves need nothing of each other
#   Then{p, q}    q (p d)
#   If{c, p, q}   p d where c d is a pair, q d where it is the atom
#   Iter{h}       d is (fuel, state). For each pair along the fuel's right
#                 spine, one turn: h state is (go, state'). Where go is a
#                 pair the loop goes on with state'; where it is the atom
#                 the loop ends there and answers state'. When the fuel
#                 runs out it answers the state it has.
#   Lit{k}        the number k
#   Prim{o}       the arithmetic o of d
# Iter is the only repetition, and its turns are no more than its fuel is
# long: so every term answers every datum. A program is a term.
type T is Data:
  Same{}
  Drop{}
  Left{}
  Right{}
  Both{p: T, q: T}
  Then{p: T, q: T}
  If{c: T, p: T, q: T}
  Iter{h: T}
  Lit{k: Nat}
  Prim{o: Op}

def op(o: Op, +d: D) -> D:
  match o:
    case Add{}:
      nat(Nat.add(num(left(d)), num(right(d))))
    case Sub{}:
      nat(Nat.sub(num(left(d)), num(right(d))))
    case Mul{}:
      nat(Nat.mul(num(left(d)), num(right(d))))
    case Div{}:
      Pair{nat(Nat.div(num(left(d)), num(right(d)))), nat(Nat.mod(num(left(d)), num(right(d))))}
    case Lt{}:
      truth(Nat.is_lt(num(left(d)), num(right(d))))
    case Eq{}:
      truth(Nat.is_eq(num(left(d)), num(right(d))))
    case Bits{}:
      nat(bits(num(d)))
    case Nodes{}:
      nat(nodes(d))
    case Cells{}:
      nat(cells(d))

# What a term answers
# -------------------

# t on d. The n is for a loop alone and is its fuel: where a term starts,
# n is the left of d. While a loop runs, n is the fuel it has left and d
# is (go, state): go a pair while the loop goes on, the atom once it has
# ended, after which the turns left change nothing.
def mean.go(+t: T, n: D, +d: D) -> D:
  match t:
    case Same{}:
      d
    case Drop{}:
      Atom{}
    case Left{}:
      left(d)
    case Right{}:
      right(d)
    case Both{p, q}:
      Pair{mean.go(p, left(d), d), mean.go(q, left(d), d)}
    case Then{p, q}:
      +x = mean.go(p, left(d), d)
      mean.go(q, left(x), x)
    case If{c, p, q}:
      pick(D, mean.go(c, left(d), d), mean.go(p, left(d), d), mean.go(q, left(d), d))
    case Iter{+h}:
      match n:
        case Atom{}:
          right(d)
        case Pair{a, b}:
          +r = mean.go(h, left(right(d)), right(d))
          mean.go(t, b, pick(D, left(d), Pair{left(r), right(r)}, d))
    case Lit{k}:
      nat(k)
    case Prim{o}:
      op(o, d)

# What the term t answers on the datum d.
def mean(+t: T, +d: D) -> D:
  mean.go(t, left(d), d)

# A loop's (go, state) after one more turn of h.
def turn(+h: T, +d: D) -> D:
  +r = mean(h, right(d))
  pick(D, left(d), Pair{left(r), right(r)}, d)

# What a run costs
# ----------------

# Time is steps: one for each form the run goes through. A loop is one
# step, and one more for each turn it runs, beside the steps of h in that
# turn; the turns it does not run cost nothing. A number and arithmetic
# are one step each, whatever the numbers.
def time.go(+t: T, n: D, +d: D) -> Nat:
  match t:
    case Same{}:
      1n
    case Drop{}:
      1n
    case Left{}:
      1n
    case Right{}:
      1n
    case Both{p, q}:
      1n+Nat.add(time.go(p, left(d), d), time.go(q, left(d), d))
    case Then{+p, q}:
      +x = mean(p, d)
      1n+Nat.add(time.go(p, left(d), d), time.go(q, left(x), x))
    case If{+c, p, q}:
      1n+Nat.add(time.go(c, left(d), d), pick(Nat, mean(c, d), time.go(p, left(d), d), time.go(q, left(d), d)))
    case Iter{+h}:
      match n:
        case Atom{}:
          1n
        case Pair{a, b}:
          Nat.add(pick(Nat, left(d), 1n+time.go(h, left(right(d)), right(d)), 0n), time.go(t, b, turn(h, d)))
    case Lit{k}:
      1n
    case Prim{o}:
      1n

# The steps of the run of t on d.
def time(+t: T, +d: D) -> Nat:
  time.go(t, left(d), d)

# Space is cells. The input is held through the run. Beside it a run holds
# the cells it makes: Right may make one (the number under a number), Both
# makes one (its pair), Lit makes one, arithmetic makes one (Div three: a
# pair of two numbers), and a loop keeps its state apart, so the whole
# state counts as made. made is how many made cells the answer may keep;
# peak is the most made cells held at one moment. The two halves of a Both
# are counted as held together, so the count stands whether they run one
# after the other or side by side. The count is generous, not the least
# one: what the answer keeps of the input is never counted twice, but a
# loop's state is.
def gives(o: Op) -> Nat:
  match o:
    case Div{}:
      3n
    case _:
      1n

def made.go(+t: T, n: D, +d: D) -> Nat:
  match t:
    case Same{}:
      0n
    case Drop{}:
      0n
    case Left{}:
      0n
    case Right{}:
      1n
    case Both{p, q}:
      1n+Nat.add(made.go(p, left(d), d), made.go(q, left(d), d))
    case Then{+p, q}:
      +x = mean(p, d)
      Nat.add(made.go(p, left(d), d), made.go(q, left(x), x))
    case If{c, p, q}:
      pick(Nat, mean(c, d), made.go(p, left(d), d), made.go(q, left(d), d))
    case Iter{h}:
      cells(mean.go(t, n, d))
    case Lit{k}:
      1n
    case Prim{o}:
      gives(o)

def made(+t: T, +d: D) -> Nat:
  made.go(t, left(d), d)

def peak.go(+t: T, n: D, +d: D) -> Nat:
  match t:
    case Same{}:
      0n
    case Drop{}:
      0n
    case Left{}:
      0n
    case Right{}:
      1n
    case Both{p, q}:
      1n+Nat.add(peak.go(p, left(d), d), peak.go(q, left(d), d))
    case Then{+p, q}:
      +x = mean(p, d)
      Nat.max(peak.go(p, left(d), d), Nat.add(made(p, d), peak.go(q, left(x), x)))
    case If{+c, p, q}:
      Nat.max(peak.go(c, left(d), d), pick(Nat, mean(c, d), peak.go(p, left(d), d), peak.go(q, left(d), d)))
    case Iter{+h}:
      match n:
        case Atom{}:
          cells(right(d))
        case Pair{a, b}:
          Nat.max(pick(Nat, left(d), Nat.add(cells(right(d)), peak.go(h, left(right(d)), right(d))), 0n), peak.go(t, b, turn(h, d)))
    case Lit{k}:
      1n
    case Prim{o}:
      gives(o)

def peak(+t: T, +d: D) -> Nat:
  peak.go(t, left(d), d)

# The cells of the run of t on d: its input, and the most it holds beside.
def space(+t: T, +d: D) -> Nat:
  Nat.add(cells(d), peak(t, d))

# A term's text
# -------------

# How long a term is: its forms.
def forms(t: T) -> Nat:
  match t:
    case Both{p, q}:
      1n+Nat.add(forms(p), forms(q))
    case Then{p, q}:
      1n+Nat.add(forms(p), forms(q))
    case If{c, p, q}:
      1n+Nat.add(forms(c), Nat.add(forms(p), forms(q)))
    case Iter{h}:
      1n+forms(h)
    case _:
      1n

# How many loops it has. A term with none is flat.
def loops(t: T) -> Nat:
  match t:
    case Both{p, q}:
      Nat.add(loops(p), loops(q))
    case Then{p, q}:
      Nat.add(loops(p), loops(q))
    case If{c, p, q}:
      Nat.add(loops(c), Nat.add(loops(p), loops(q)))
    case Iter{h}:
      1n+loops(h)
    case _:
      0n

# A bound
# -------

# A bound is a term too. On the datum a program is about to run on, it
# answers (steps, cells): two numbers.
def said_time(+b: T, +d: D) -> Nat:
  num(left(mean(b, d)))

def said_space(+b: T, +d: D) -> Nat:
  num(right(mean(b, d)))

# A program in the world
# ----------------------

# The only effect is being called again. A program is a step: on
# (state, input) it answers (state', output). The world calls it with the
# atom for a first state, shows each output, and hands each state' back
# with the next input. What it shows, given the inputs the world has and
# the state s it starts from (the atom, for a new session):
def session(+t: T, inputs: List<&2, D>, s: D) -> List<&2, D>:
  match inputs:
    case Nil{}:
      []
    case Con{i, rest}:
      +r = mean(t, Pair{s, i})
      right(r) <> session(t, rest, left(r))

# A text
# ------

# What a text of the surface language is, once accepted: the step it
# defines, and the laws it states. A law is a term that takes its
# arguments, as one datum, to true or false.
type Built is Data:
  Built{step: T, laws: List<&2, T>}

def step(b: Built) -> T:
  match b:
    case Built{s, ls}:
      s

def laws(b: Built) -> List<&2, T>:
  match b:
    case Built{s, ls}:
      ls

# The k-th law of a list (the first is 0); past its end, the law that is
# always true.
def claim(ls: List<&2, T>, k: Nat) -> T:
  match ls:
    case Nil{}:
      Both{Drop{}, Drop{}}
    case Con{l, rest}:
      match k:
        case 0n:
          l
        case 1n+j:
          claim(rest, j)
