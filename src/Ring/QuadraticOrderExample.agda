{-# OPTIONS --safe --without-K #-}

-- Eisenstein integers ℤ[ω], ω² = −ω − 1: (2 + ω)(1 − ω) = 3, and the
-- norms multiply: N(2 + ω) = 3, N(1 − ω) = 3, N(3) = 9.
module Ring.QuadraticOrderExample where

open import Data.Integer.Base using (+_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Ring.QuadraticOrder
module E = Ring.QuadraticOrder +-*-commutativeRing (- + 1) (+ 1)
open E using (_+ω_; _⊗_; norm)

product : (+ 2 +ω + 1) ⊗ (+ 1 +ω - + 1) ≡ (+ 3 +ω + 0)
product = refl

norm-two-plus-ω : norm (+ 2 +ω + 1) ≡ + 3
norm-two-plus-ω = refl

norm-three : norm (+ 3 +ω + 0) ≡ + 9
norm-three = refl
