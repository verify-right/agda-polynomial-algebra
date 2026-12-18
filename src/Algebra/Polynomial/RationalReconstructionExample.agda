{-# OPTIONS --safe --without-K #-}
-- Padé approximation over 𝔽₇. Reconstruct 1/(1 − X) from its truncation
-- a = 1 + X + X² + X³ modulo m = X⁴ with k = 2: deg r < 2, deg t ≤ 2.
-- Euclid on (X⁴, a) stops after one division, X⁴ = (X − 1)·a + 1, and
-- returns r = 1, t = 1 − X = 1 + 6X (up to trailing zero coefficients):
-- t·a = 1 − X⁴ ≡ 1 (mod X⁴).
module Algebra.Polynomial.RationalReconstructionExample where

open import Data.Nat.Base using (zero; suc; s≤s; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing; _*_; 1#)

inverse : ∀ x → x ≢ 0F → ∃ λ y → x * y ≡ 1#
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl
inverse 2F _ = 4F , refl
inverse 3F _ = 5F , refl
inverse 4F _ = 2F , refl
inverse 5F _ = 3F , refl
inverse 6F _ = 6F , refl

open import Algebra.Polynomial.Base isCommutativeRing using (Poly; coeff)
open import Algebra.Polynomial.Degree isCommutativeRing _≟_ using (Degree; degree-at)
open import Algebra.Polynomial.RationalReconstruction isCommutativeRing _≟_ inverse (λ ()) using (reconstruct; Result)

m a : Poly
m = 0F ∷ 0F ∷ 0F ∷ 0F ∷ 1F ∷ []
a = 1F ∷ 1F ∷ 1F ∷ 1F ∷ []

Dm : Degree m 4
Dm = degree-at (λ ()) λ
  { zero () ; (suc zero) (s≤s ()) ; (suc (suc zero)) (s≤s (s≤s ())) ; (suc (suc (suc zero))) (s≤s (s≤s (s≤s ())))
  ; (suc (suc (suc (suc zero)))) (s≤s (s≤s (s≤s (s≤s ())))) ; (suc (suc (suc (suc (suc n))))) _ → refl }

R : Result m a 4 2
R = reconstruct m a 4 2 Dm (s≤s (s≤s z≤n))

-- r = 1 and t = 1 + 6X, as coefficients.
r-value : coeff (Result.r R) 0 ≡ 1F
r-value = refl

r-linear : coeff (Result.r R) 1 ≡ 0F
r-linear = refl

t-value : coeff (Result.t R) 0 ≡ 1F
t-value = refl

t-linear : coeff (Result.t R) 1 ≡ 6F
t-linear = refl

t-quadratic : coeff (Result.t R) 2 ≡ 0F
t-quadratic = refl
