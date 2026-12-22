{-# OPTIONS --safe --erasure #-}
module Erased where
data N : Set where
  z : N
  s : N -> N
leak : (@0 x : N) -> N
leak x = x
