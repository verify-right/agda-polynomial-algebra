{-# OPTIONS --safe --cubical-compatible #-}
module Polynomial.BerlekampWelchUniquenessExample where

open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.List.Base using ([]; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.AllPairs as Pairs
open import Data.Nat.Base using (s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.Dense Z.+-*-commutativeRing using (Poly; con; eval)
import Polynomial.BerlekampWelchUniqueness Z.+-*-commutativeRing as U

module Integer = U.Unique (λ a → a Z.≟ + 0) (λ a b → Z.i*j≡0⇒i≡0∨j≡0 a)

-- Degree-zero q=2, p=2 and E=1 agree at 0, and hence at 3.
q p e : Poly 0
q = con (+ 2)
p = con (+ 2)
e = con (+ 1)

example : eval q (+ 3) ≡ eval p (+ 3) * eval e (+ 3)
example = Integer.evaluations q p e ((+ 0) ∷ []) (All.[] Pairs.∷ Pairs.[]) (refl All.∷ All.[]) (s≤s z≤n) (+ 3)
