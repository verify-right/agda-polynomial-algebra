{-# OPTIONS --safe --without-K #-}
-- Executable check of the Witt addition polynomials for p = 2 with one variable pair (x₀, y₀), computed by Dwork's
-- exact-division construction and evaluated at integer points.
-- Expected (Witt, p = 2):  S₀ = x₀ + y₀,  S₁ = x₁ + y₁ − x₀y₀  (here x₁ = y₁ = 0).
module Polynomial.WittExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Polynomial.Multivariate ℤP.+-*-commutativeRing using (Multi)
import Polynomial.MkHom
two-prime : Prime 2
two-prime = from-yes (prime? 2)

import Polynomial.WittAddition 1 1 two-prime as W

import Algebra.Morphism.Construct.Identity as Id
open import Polynomial.Multivariate ℤP.+-*-commutativeRing using (module Eval)
import Algebra.Bundles as B
private module ℤR = B.CommutativeRing ℤP.+-*-commutativeRing

module Ev = Eval ℤP.+-*-commutativeRing (λ x → x) (Id.isRingHomomorphism ℤR.rawRing ℤR.refl)

point : Fin 2 → ℤ
point zero = + 3
point (suc _) = + 5

S₀-value : Ev.ev 2 (W.S 0) point ≡ + 8
S₀-value = refl

S₁-value : Ev.ev 2 (W.S 1) point ≡ -[1+ 14 ]
S₁-value = refl

-- w₂: x₀⁴ + y₀⁴ = S₀⁴ + 2 S₁² + 4 S₂ gives S₂ = (81 + 625 − 4096 − 450)/4 = −960.
S₂-value : Ev.ev 2 (W.S 2) point ≡ -[1+ 959 ]
S₂-value = refl
