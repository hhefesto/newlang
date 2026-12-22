{-# OPTIONS --safe #-}
module NonTerm where
data N : Set where
  z : N
  s : N -> N
loop : N -> N
loop n = loop (s n)
