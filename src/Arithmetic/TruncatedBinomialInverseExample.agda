{-# OPTIONS --safe --without-K #-}
-- Over ℤ with u = 3, v = 2, j = 2, N = 1 (L = 3):
--   (u − v)² · S = 7 = u³ − v²·E = 27 − 4·5,  and c 2 i = i + 1.
module Arithmetic.TruncatedBinomialInverseExample where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.TruncatedBinomialInverse +-*-commutativeRing

counts : (coeff 2 0 ≡ 1) × (coeff 2 1 ≡ 2) × (coeff 2 2 ≡ 3)
counts = refl , refl , refl

module _ where
  open import Data.Integer.Base using (_*_; _-_)

  lhs : (dpow (+ 3) (+ 2) 2 * S (+ 3) (+ 2) 1 2) ≡ + 7
  lhs = refl

  remainder : E (+ 3) (+ 2) 1 2 ≡ + 5
  remainder = refl

  identity : (dpow (+ 3) (+ 2) 2 * S (+ 3) (+ 2) 1 2) ≡ ((+ 3) ^ 3 - ((+ 2) ^ 2 * E (+ 3) (+ 2) 1 2))
  identity = truncated-inverse (+ 3) (+ 2) 2 1
