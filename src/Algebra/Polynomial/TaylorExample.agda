{-# OPTIONS --safe --without-K #-}
-- f = (X − 1)²(X − 2) over 𝔽₇. Its Taylor expansion at 1 is
-- f(X + 1) = X²(X − 1) = X³ − X², with coefficients 0, 0, 6, 1
-- (`jet`). The vanishing 2-jet gives (X − 1)² ∣ f (`double-root`); the
-- coefficient 6 ≠ 0 shows that the multiplicity is exactly 2.
module Algebra.Polynomial.TaylorExample where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Fin.Patterns using (0F; 1F; 2F; 6F)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing)
open import Algebra.Polynomial.Base isCommutativeRing
open import Algebra.Polynomial.Degree isCommutativeRing _≟_ hiding (module Domain)
open import Algebra.Polynomial.Taylor isCommutativeRing

f : Poly
f = pow (minus 1F) 2 *ₚ minus 2F

jet : taylor 1F f ≈ₚ (0F ∷ 0F ∷ 6F ∷ 1F ∷ [])
jet = from-yes (taylor 1F f ≈? (0F ∷ 0F ∷ 6F ∷ 1F ∷ []))

double-root : pow (minus 1F) 2 ∣ f
double-root = jet⇒divides 1F f 2 λ { zero _ → at jet 0 ; (suc zero) _ → at jet 1 ; (suc (suc k)) (s≤s (s≤s ())) }

exact : coeff (taylor 1F f) 2 ≡ 6F
exact = at jet 2
