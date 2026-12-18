import Base
import ./Spec.bend as S

# The benchmark programs of the measured laws (README.md), as terms of the
# core, and their inputs, as data. Each program is a step: on
# (state, input) it answers (state', output). Each is run from the first
# state, the atom, on one input: on first(input).
#
# This file is the human's, as Spec.bend is. It is not an implementation
# and nothing here is fast: Judge.bend builds the same inputs through the
# implementation's own names.

# Pieces
# ------

# 1, which is true.
def one() -> S.T:
  S.Lit{1n}

# A turn's answer: go on with what f answers, or end with it.
def go(f: S.T) -> S.T:
  S.Both{one(), f}

def stop(f: S.T) -> S.T:
  S.Both{S.Drop{}, f}

# The arithmetic o of (p d, q d).
def on(o: S.Op, p: S.T, q: S.T) -> S.T:
  S.Then{S.Both{p, q}, S.Prim{o}}


# The datum a new session's first call is on: (the atom, input).
def first(i: S.D) -> S.D:
  S.Pair{S.Atom{}, i}

# counter
# -------

# A running total: (s, i) -> (s + i, s + i). No loop.
# Sizes: n = 10, 100, 1000, 10000, 100000, 1000000, 10000000: add n to 0.
def counter() -> S.T:
  S.Then{S.Prim{S.Add{}}, S.Both{S.Same{}, S.Same{}}}

def counter.in(n: Nat) -> S.D:
  S.nat(n)

# gcd
# ---

# (s, (a, b)) -> (s, the greatest common divisor of a and b), by Euclid's
# algorithm with division: one loop.
#
# (a, b) is put larger first, as (x, y). Where y is 0 the answer is x.
# Otherwise a turn takes (x, y) to (y, x mod y) and ends when x mod y is
# 0, with y the answer. Euclid's algorithm on x >= y >= 1 takes no more
# divisions than 13 * bits(y) / 9 + 1 (if it takes n, y is at least the
# Fibonacci number n + 1): that is the fuel, so the loop's turns are known
# from y's length alone, and two Fibonacci numbers in a row use nearly all
# of it.
# Sizes: k = 10, 15, 20, 25, 30: the input is (fib(k + 1), fib(k)), with
# fib(1) = fib(2) = 1; at 10 it is (89, 55), at 30 (1346269, 832040).
def gcd.order() -> S.T:
  S.If{S.Prim{S.Lt{}}, S.Both{S.Right{}, S.Left{}}, S.Same{}}

def gcd.fuel() -> S.T:
  on(S.Add{}, S.Then{on(S.Div{}, on(S.Mul{}, S.Lit{13n}, S.Then{S.Right{}, S.Prim{S.Bits{}}}), S.Lit{9n}), S.Left{}}, one())

# (x, y) -> (go, (y, r)): go on while the remainder r is not 0.
def gcd.end() -> S.T:
  S.If{S.Right{}, go(S.Same{}), stop(S.Same{})}

def gcd.turn() -> S.T:
  S.Then{S.Both{S.Right{}, S.Then{S.Prim{S.Div{}}, S.Right{}}}, gcd.end()}

# (a, b) -> their greatest common divisor, with the turn given.
def gcd.of(turn: S.T) -> S.T:
  S.Then{gcd.order(), S.If{S.Right{}, S.Then{S.Both{gcd.fuel(), S.Same{}}, S.Then{S.Iter{turn}, S.Left{}}}, S.Left{}}}

def gcd() -> S.T:
  S.Both{S.Left{}, S.Then{S.Right{}, gcd.of(gcd.turn())}}

def fib.go(k: Nat, a: Nat, +b: Nat) -> Nat:
  match k:
    case 0n:
      a
    case 1n+p:
      fib.go(p, b, Nat.add(a, b))

def fib(k: Nat) -> Nat:
  fib.go(k, 0n, 1n)

def gcd.in(+k: Nat) -> S.D:
  S.Pair{S.nat(fib(1n+k)), S.nat(fib(k))}

# gcdmod
# ------

# The same, with no division: the remainder is a loop inside Euclid's
# loop. On (x, y) with y >= 1, its state is (r, y), from r = x: a turn
# takes y from r, and it ends when r < y. Its fuel is x: its turns are the
# quotient, which the fuel does not know.
# Sizes and inputs: as gcd.
def gcdmod.rem() -> S.T:
  S.Then{S.Both{S.Left{}, S.Same{}}, S.Then{S.Iter{S.If{S.Prim{S.Lt{}}, stop(S.Same{}), go(S.Both{S.Prim{S.Sub{}}, S.Right{}})}}, S.Left{}}}

def gcdmod.turn() -> S.T:
  S.Then{S.Both{S.Right{}, gcdmod.rem()}, gcd.end()}

def gcdmod() -> S.T:
  S.Both{S.Left{}, S.Then{S.Right{}, gcd.of(gcdmod.turn())}}

# sumlist
# -------

# (s, list) -> (s, the sum of the list's numbers): one loop, its fuel the
# list itself, its state (what is left of the list, the sum so far).
# Sizes: n = 3, 10, 100, 1000, 10000: a list of n numbers, 1000 each.
def sumlist.turn() -> S.T:
  go(S.Both{S.Then{S.Left{}, S.Right{}}, S.Then{S.Both{S.Then{S.Left{}, S.Left{}}, S.Right{}}, S.Prim{S.Add{}}}})

def sumlist() -> S.T:
  S.Both{S.Left{}, S.Then{S.Right{}, S.Then{S.Both{S.Same{}, S.Both{S.Same{}, S.Drop{}}}, S.Then{S.Iter{sumlist.turn()}, S.Right{}}}}}

def rep(n: Nat, +x: S.D) -> S.D:
  match n:
    case 0n:
      S.Atom{}
    case 1n+p:
      S.Pair{x, rep(p, x)}

def sumlist.in(n: Nat) -> S.D:
  rep(n, S.nat(1000n))

# loop
# ----

# (s, n) -> (s, 2 * n): from 0, n turns that each put two pairs on. No
# arithmetic.
# Size: n = 20000000.
def loop() -> S.T:
  S.Both{S.Left{}, S.Then{S.Both{S.Right{}, S.Drop{}}, S.Iter{go(S.Both{S.Drop{}, S.Both{S.Drop{}, S.Same{}}})}}}

def loop.in(n: Nat) -> S.D:
  S.nat(n)

# Work that splits
# ----------------

# n -> 1 + 2 + ... + n, by a loop of n turns on (j, sum), from (n, 0).
def tri() -> S.T:
  S.Then{S.Both{S.Same{}, S.Both{S.Same{}, S.Drop{}}}, S.Then{S.Iter{go(S.Both{on(S.Sub{}, S.Left{}, one()), S.Prim{S.Add{}}})}, S.Right{}}}

# maptree k: (s, tree) -> (s, the tree with tri of each leaf). The term is
# a full tree of 2^k - 1 Boths, k deep, a tri at each of its 2^k leaves:
# each Both hands its left half the left of its datum and its right half
# the right.
# Size: k = 12, on a full tree k deep whose 4096 leaves are each 10000.
def tree(+k: Nat, +leaf: S.T) -> S.T:
  match k:
    case 0n:
      leaf
    case 1n+j:
      S.Both{S.Then{S.Left{}, tree(j, leaf)}, S.Then{S.Right{}, tree(j, leaf)}}

def maptree(k: Nat) -> S.T:
  S.Both{S.Left{}, S.Then{S.Right{}, tree(k, tri())}}

def full(+k: Nat, +x: S.D) -> S.D:
  match k:
    case 0n:
      x
    case 1n+j:
      S.Pair{full(j, x), full(j, x)}

def maptree.in(k: Nat, m: Nat) -> S.D:
  full(k, S.nat(m))

# sumrange k: (s, n) -> (s, tri(n) + tri(n + 1) + ... + tri(n + 2^k - 1)).
# A full tree of Boths again, but here both halves read the same number:
# the left half takes n, the right half n + 2^l where l levels are below
# it, and each Both's two answers are added.
# Size: k = 12, on n = 10000.
def range(+l: Nat) -> S.T:
  match l:
    case 0n:
      tri()
    case 1n+j:
      S.Then{S.Both{range(j), S.Then{on(S.Add{}, S.Same{}, S.Lit{Nat.pow(2n, j)}), range(j)}}, S.Prim{S.Add{}}}

def sumrange(k: Nat) -> S.T:
  S.Both{S.Left{}, S.Then{S.Right{}, range(k)}}

def sumrange.in(n: Nat) -> S.D:
  S.nat(n)
