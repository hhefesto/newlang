# Four definitions of newlang's lib/Prelude.surface (at 6f9d830), written
# again in Bend as they are there: length, map, append, and sum, which is
# a left fold of addition from 0 (sum = foldMonoidLeft addition).
# LAWS.bend states what newlang's checker could not prove, or could not
# state, about them; PROOF.bend proves it by hand, by induction.

import Base

def length(-A: Data, xs: List<&2, A>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case _ <> t:
      1n+length(A, t)

def append(-A: Data, xs: List<&2, A>, ys: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      ys
    case h <> t:
      h <> append(A, t, ys)

# foldl (+) acc
def sum.go(xs: List<&2, Nat>, acc: Nat) -> Nat:
  match xs:
    case Nil{}:
      acc
    case h <> t:
      sum.go(t, Nat.add(acc, h))

def sum(xs: List<&2, Nat>) -> Nat:
  sum.go(xs, 0n)

# map, as Base's List.map takes it: the function in ~ mode, over Base's
# default lists; and length again for those lists (newlang has one
# length; Bend's lists here come in two kinds)
def map(~A: Type, ~B: Type, ~f: A -> B, xs: List<A>) -> List<B>:
  match xs:
    case Nil{}:
      Nil{}
    case h <> t:
      f(h) <> map(~A, ~B, ~f, t)

def len(~A: Type, xs: List<A>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case _ <> t:
      1n+len(~A, t)
