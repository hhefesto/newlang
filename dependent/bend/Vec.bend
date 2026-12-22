# probe/Vec.surface again, with the index in the type: Bend has no
# inductive families, but a type is a term, so Vec(A, n) is a function
# from n to a type, computed by recursion on n (n pairs ending in Unit).
# `bend Vec.bend` checks it; Bad.bend beside it is the wrong use, refused.

import Base

def Vec(-A: Type, n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      A & Vec(A, p)

def rep(-A: Data, n: Nat, +x: A) -> Vec(A, n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (x, rep(A, p, x))

# no case for an empty vector: its type, A & Vec(A, n), has none
def vhead(-A: Type, -n: Nat, v: Vec(A, 1n+n)) -> A:
  (h, _) = v
  h

def zipSame(-A: Type, -B: Type, n: Nat, xs: Vec(A, n), ys: Vec(B, n)) -> Vec(A & B, n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (x, xt) = xs
      (y, yt) = ys
      ((x, y), zipSame(A, B, p, xt, yt))

def firstOf(n: Nat, +x: Nat) -> Nat:
  vhead(Nat, n, rep(Nat, 1n+n, x))

def main() -> Nat:
  firstOf(3n, 7n)
