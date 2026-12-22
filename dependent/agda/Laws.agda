{-# OPTIONS --safe --without-K #-}
-- The same three laws of newlang's prelude that dependent/bend proves,
-- and the same length-indexed lists that probe/Vec.surface writes with
-- contracts, in Agda, with no library: every definition is here, so
-- `agda Laws.agda` checks the whole file on its own (--safe: no
-- postulates, no unchecked pragmas).

module Laws where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

{-# BUILTIN NATURAL Nat #-}

_+_ : Nat -> Nat -> Nat
zero  + n = n
suc m + n = suc (m + n)

infixr 5 _::_
data List (A : Set) : Set where
  []   : List A
  _::_ : A -> List A -> List A

infix 4 _==_
data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

cong : {A B : Set} (f : A -> B) {x y : A} -> x == y -> f x == f y
cong f refl = refl

sym : {A : Set} {x y : A} -> x == y -> y == x
sym refl = refl

trans : {A : Set} {x y z : A} -> x == y -> y == z -> x == z
trans refl q = q

-- newlang's prelude, as dependent/bend/Prelude.bend writes it
length : {A : Set} -> List A -> Nat
length []        = zero
length (_ :: xs) = suc (length xs)

map : {A B : Set} -> (A -> B) -> List A -> List B
map f []        = []
map f (x :: xs) = f x :: map f xs

append : {A : Set} -> List A -> List A -> List A
append []        ys = ys
append (x :: xs) ys = x :: append xs ys

-- sum is a left fold of addition from 0 (newlang: foldMonoidLeft addition)
sum-go : List Nat -> Nat -> Nat
sum-go []        acc = acc
sum-go (x :: xs) acc = sum-go xs (acc + x)

sum : List Nat -> Nat
sum xs = sum-go xs zero

-- the three laws newlang 6f9d830 cannot prove or cannot state

map-length : {A B : Set} (f : A -> B) (xs : List A) -> length (map f xs) == length xs
map-length f []        = refl
map-length f (x :: xs) = cong suc (map-length f xs)

+-assoc : (a b c : Nat) -> (a + b) + c == a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-zero : (a : Nat) -> a + zero == a
+-zero zero    = refl
+-zero (suc a) = cong suc (+-zero a)

-- folding over xs ++ ys is folding over xs, then over ys
go-append : (xs : List Nat) (a : Nat) (ys : List Nat) ->
            sum-go (append xs ys) a == sum-go ys (sum-go xs a)
go-append []        a ys = refl
go-append (x :: xs) a ys = go-append xs (a + x) ys

-- the accumulator comes out of the fold
go-shift : (ys : List Nat) (a : Nat) -> sum-go ys a == a + sum-go ys zero
go-shift []        a = sym (+-zero a)
go-shift (y :: ys) a =
  trans (go-shift ys (a + y))
    (trans (+-assoc a y (sum-go ys zero))
      (cong (a +_) (sym (go-shift ys y))))

sum-append : (xs ys : List Nat) -> sum (append xs ys) == sum xs + sum ys
sum-append xs ys = trans (go-append xs zero ys) (go-shift ys (sum-go xs zero))

append-assoc : {A : Set} (xs ys zs : List A) ->
               append (append xs ys) zs == append xs (append ys zs)
append-assoc []        ys zs = refl
append-assoc (x :: xs) ys zs = cong (x ::_) (append-assoc xs ys zs)

-- length-indexed lists: the index is in the type, an inductive family

data Vec (A : Set) : Nat -> Set where
  []   : Vec A zero
  _::_ : {n : Nat} -> A -> Vec A n -> Vec A (suc n)

data _×_ (A B : Set) : Set where
  _,_ : A -> B -> A × B

rep : {A : Set} (n : Nat) -> A -> Vec A n
rep zero    x = []
rep (suc n) x = x :: rep n x

-- no case for []: the type says there is none
vhead : {A : Set} {n : Nat} -> Vec A (suc n) -> A
vhead (x :: _) = x

zipSame : {A B : Set} {n : Nat} -> Vec A n -> Vec B n -> Vec (A × B) n
zipSame []        []        = []
zipSame (x :: xs) (y :: ys) = (x , y) :: zipSame xs ys

firstOf : Nat -> Nat -> Nat
firstOf n x = vhead (rep (suc n) x)

-- the law newlang proves with contracts holds by the type alone: the
-- length of a Vec A n is n
vlength : {A : Set} {n : Nat} -> Vec A n -> Nat
vlength {n = n} _ = n

zipLen : (n x y : Nat) -> vlength (zipSame (rep n x) (rep n y)) == n
zipLen n x y = refl
