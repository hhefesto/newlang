{-# OPTIONS --safe #-}
module Linear where
data N : Set where
  z : N
  s : N -> N
data P2 : Set where
  p : N -> N -> P2
twice : (@1 x : N) -> P2
twice x = p x x
