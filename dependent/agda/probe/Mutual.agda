{-# OPTIONS --safe #-}
module Mutual where
data N : Set where
  z : N
  s : N -> N
data B : Set where
  t f : B
even : N -> B
odd : N -> B
even z = t
even (s n) = odd n
odd z = f
odd (s n) = even n
