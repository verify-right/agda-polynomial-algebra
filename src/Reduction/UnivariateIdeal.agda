{-# OPTIONS --safe --without-K #-}
-- Remainder of a polynomial modulo a monic H, as an ideal-membership statement in R[X] (`Polynomial.ListRing`).
-- For F ∈ R[X] (coefficient list) and H = `monic h` of degree p:
--   * `ideal`: F = Q·H + F̄ with the explicit quotient Q = `quotientₚ h F`;
--   * `bounded`: F̄ has exactly p coefficients, so deg F̄ < p (the zero polynomial is the all-zero list).
-- From `Reduction.Univariate.witness` and `Reduction.MonicSemantics.compose-sem`.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.UnivariateIdeal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; 0#; refl; sym)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; toList; fromList; _++_; replicate)
open import Data.List.Base as L using (List; length)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using ([]; _∷_)
import Relation.Binary.PropositionalEquality as P
import Polynomial.Monic R as M
open import Polynomial.ListRing R using (Poly; _≈ₚ_; coeffs; ≈-refl; ≈-sym; ≈-trans; cons-cong; _+ₚ_; _*ₚ_)
open import Reduction.Univariate R using (reduce; witness)
open import Reduction.MonicSemantics R using (monic; compose-sem)

reduceₚ : ∀ {p} → Vec Carrier p → Poly → Poly
reduceₚ h F = toList (reduce h (fromList F))

quotientₚ : ∀ {p} → Vec Carrier p → Poly → Poly
quotientₚ h F = toList (M.quotient h (fromList F))

bounded : ∀ {p} (h : Vec Carrier p) F → length (reduceₚ h F) P.≡ p
bounded h F = Data.Vec.Properties.length-toList (reduce h (fromList F))
  where import Data.Vec.Properties

private
  ≋⇒≈ₚ : ∀ {n} {u v : Vec Carrier n} → u M.≋ v → toList u ≈ₚ toList v
  ≋⇒≈ₚ [] = ≈-refl
  ≋⇒≈ₚ (e ∷ es) = cons-cong e (≋⇒≈ₚ es)

  zeros≈[] : ∀ p → toList (M.zeros p) ≈ₚ L.[]
  zeros≈[] zero = ≈-refl
  zeros≈[] (suc p) = coeffs λ { zero → refl ; (suc n) → _≈ₚ_.at (zeros≈[] p) n }

  drop-zeros : ∀ {n} p (w : Vec Carrier n) → toList (w ++ M.zeros p) ≈ₚ toList w
  drop-zeros p [] = zeros≈[] p
  drop-zeros p (x ∷ w) = cons-cong refl (drop-zeros p w)

ideal : ∀ {p} (h : Vec Carrier p) (F : Poly) → F ≈ₚ ((quotientₚ h F *ₚ monic h) +ₚ reduceₚ h F)
ideal {p} h F = ≈-sym (≈-trans (≈-sym (compose-sem h (M.quotient h (fromList F)) (reduce h (fromList F))))
  (≈-trans (≋⇒≈ₚ (witness h (fromList F))) (≈-trans (drop-zeros p (fromList F))
    (P.subst (λ G → toList (fromList F) ≈ₚ G) (Data.Vec.Properties.toList∘fromList F) ≈-refl))))
  where import Data.Vec.Properties
