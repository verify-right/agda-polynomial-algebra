{-# OPTIONS --safe --without-K #-}
-- Computations in ℤ[x₀,x₁]/(xᵢ² − xᵢ).
module Polynomial.BooleanQuotientExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; [])
import Data.List.Base as L
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.BooleanQuotient +-*-commutativeRing

-- x₀·x₁ has table 1 at S = {0,1}.
x₀x₁ : _
x₀x₁ = bmul (monomial (true ∷ false ∷ [])) (monomial (false ∷ true ∷ []))

_ : x₀x₁ (true ∷ true ∷ []) ≡ + 1
_ = refl

_ : x₀x₁ (true ∷ false ∷ []) ≡ + 0
_ = refl

-- (x₀ + x₁)² = x₀ + x₁ + 2x₀x₁: the coefficient of x₀x₁ is 2.
s₂ : _
s₂ = bmul (monomial (true ∷ false ∷ []) ⊕ monomial (false ∷ true ∷ [])) (monomial (true ∷ false ∷ []) ⊕ monomial (false ∷ true ∷ []))

_ : s₂ (true ∷ true ∷ []) ≡ + 2
_ = refl

_ : s₂ (true ∷ false ∷ []) ≡ + 1
_ = refl

-- Reduction: 3x² − x ↦ 2x in ℤ[x]/(x² − x), table (0 ↦ 0, 1 ↦ 2).
_ : reduce 1 ((+ 0) L.∷ -[1+ 0 ] L.∷ (+ 3) L.∷ L.[]) (true ∷ []) ≡ + 2
_ = refl

_ : reduce 1 ((+ 0) L.∷ -[1+ 0 ] L.∷ (+ 3) L.∷ L.[]) (false ∷ []) ≡ + 0
_ = refl
