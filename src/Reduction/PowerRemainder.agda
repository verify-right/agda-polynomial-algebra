{-# OPTIONS --safe --without-K #-}
-- Remainder modulo G^r for a monic G of degree d (one variable).
--   `power-ideal`: F = Q·G^r + F̄ with explicit Q;  `power-bounded`: F̄ has r·d coefficients (deg F̄ < r·d).
open import Algebra.Bundles using (CommutativeRing)
module Reduction.PowerRemainder {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.List.Base using (length)
import Relation.Binary.PropositionalEquality as P
open import Polynomial.ListRing R using (Poly; _≈ₚ_; ≈-trans; _+ₚ_; _*ₚ_; +-cong; *-congʳ; ≈-refl)
open import Polynomial.ListTaylor R using (pow)
open import Polynomial.MixedRadixBasis R using (Monic)
open import Reduction.MonicPower R using (Monic-pow; lower; lower-monic)
open import Reduction.UnivariateIdeal R using (reduceₚ; quotientₚ; ideal; bounded)

module _ {d : ℕ} (G : Poly) (monicG : Monic d G) (r : ℕ) where
  private h = lower (r ℕ.* d) (pow G r)

  remainder : Poly → Poly
  remainder = reduceₚ h

  quotient : Poly → Poly
  quotient = quotientₚ h

  power-ideal : ∀ F → F ≈ₚ ((quotient F *ₚ pow G r) +ₚ remainder F)
  power-ideal F = ≈-trans (ideal h F) (+-cong (*-congʳ (quotient F) (lower-monic (r ℕ.* d) (Monic-pow monicG r))) ≈-refl)

  power-bounded : ∀ F → length (remainder F) P.≡ r ℕ.* d
  power-bounded = bounded h
