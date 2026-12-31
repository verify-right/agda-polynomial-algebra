{-# OPTIONS --safe --without-K #-}
-- The monogenic extension R[X]/(f) for a monic f over any commutative ring R.
--
-- f = h₀ + h₁X + … + h_{d−1}X^{d−1} + X^d is given by h : Vec R d, and
-- R[X]/(f) is `Polynomial.ModIdeal` of R[X]. Every class has exactly one
-- representative with d coefficients, so 1, x, …, x^{d−1} is a basis:
--   * `norm-correct`: p ≡ norm p mod f;
--   * `unique`: representatives with d coefficients that are congruent mod f
--     are equal;
--   * `minimal`: a polynomial with d coefficients that vanishes at x is zero,
--     so f is the minimal polynomial of x = X mod f;
--   * `companion`: x·r is represented by `shiftᶜ r`, one step of monic
--     division of X·r. This linear map on Vec R d is the companion matrix of f.
-- Determinants are not used; this library does not depend on a determinant.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter V, §1, Proposition 1.4.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `AdjoinRoot.powerBasis'` (Mathlib/RingTheory/AdjoinRoot.lean).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; toList; fromList; head)
module Polynomial.Monogenic {c ℓ} (R : CommutativeRing c ℓ) {d : ℕ} (h : Vec (CommutativeRing.Carrier R) d) where

open CommutativeRing R using (Carrier; _≈_; 0#; refl)
open import Data.List.Base as L using (List)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using ([]; _∷_)
import Data.Vec.Properties as VecP
import Relation.Binary.PropositionalEquality as P
import Polynomial.Monic R as M
open M using (_≋_; ≋-refl; ≋-sym; ≋-trans; zeros; compose; restore; step)
open import Polynomial.ListRing R
open import Reduction.MonicSemantics R using (monic; restore-sem; compose-sem)
open import Reduction.UnivariateIdeal R using (ideal; reduceₚ; quotientₚ)
open import Reduction.Univariate R using (reduce)
import Polynomial.ModIdeal polyRing (monic h) as Q

f : Poly
f = monic h

-- R[X]/(f): polynomials with equality modulo f.
Ring : CommutativeRing c _
Ring = Q.Mod

open Q using (_≈ᵖ_; cong-by) public

norm : Poly → Vec Carrier d
norm p = reduce h (fromList p)

private
  -- Multiples of f in either order.
  flip : ∀ {p r} w → p ≈ₚ (w *ₚ f) +ₚ r → p ≈ᵖ r
  flip {p} {r} w e = cong-by w (≈-trans e (≈-trans (+-comm (w *ₚ f) r) (+-cong ≈-refl (*-comm w f))))

  vec-ext : ∀ {n} (u v : Vec Carrier n) → toList u ≈ₚ toList v → u ≋ v
  vec-ext [] [] _ = []
  vec-ext (a ∷ u) (b ∷ v) e = ≈-head e ∷ vec-ext u v (≈-tail e)

  zeros≈[] : ∀ n → toList (zeros n) ≈ₚ L.[]
  zeros≈[] zero = ≈-refl
  zeros≈[] (suc n) = coeffs λ { zero → refl ; (suc k) → at (zeros≈[] n) k }

norm-correct : ∀ p → p ≈ᵖ toList (norm p)
norm-correct p = flip (quotientₚ h p) (ideal h p)

unique : (r s : Vec Carrier d) → toList r ≈ᵖ toList s → r ≋ s
unique r s (cong-by w e) = ≋-sym (proj₂ (M.unique h qv (zeros n) s r (vec-ext _ _ lists)))
  where
  n = L.length w
  qv = fromList w
  lists : toList (compose h qv s) ≈ₚ toList (compose h (zeros n) r)
  lists = ≈-trans (compose-sem h qv s)
    (≈-trans (+-cong (*-congˡ f (P.subst (λ v → v ≈ₚ w) (P.sym (VecP.toList∘fromList w)) ≈-refl)) ≈-refl)
    (≈-trans (≈-trans (+-comm (w *ₚ f) (toList s)) (+-cong ≈-refl (*-comm w f)))
    (≈-trans (≈-sym e)
    (≈-sym (≈-trans (compose-sem h (zeros n) r)
      (+-cong (zero-* f (zeros≈[] n)) ≈-refl))))))

norm-cong : ∀ {p q} → p ≈ᵖ q → norm p ≋ norm q
norm-cong {p} {q} e = unique (norm p) (norm q) (Q.trans′ (Q.sym′ (norm-correct p)) (Q.trans′ e (norm-correct q)))

norm-toList : (r : Vec Carrier d) → norm (toList r) ≋ r
norm-toList r = unique _ r (Q.sym′ (norm-correct (toList r)))

minimal : (r : Vec Carrier d) → toList r ≈ᵖ L.[] → toList r ≈ₚ L.[]
minimal r e = ≈-trans (to (unique r (zeros d) (Q.trans′ e (Q.lift (≈-sym (zeros≈[] d)))))) (zeros≈[] d)
  where
  to : ∀ {n} {u v : Vec Carrier n} → u ≋ v → toList u ≈ₚ toList v
  to [] = ≈-refl
  to (x ∷ xs) = cons-cong x (to xs)

-- Multiplication by x.
shiftᶜ : Vec Carrier d → Vec Carrier d
shiftᶜ r = step h (0# ∷ r)

companion : (r : Vec Carrier d) → (X *ₚ toList r) ≈ᵖ toList (shiftᶜ r)
companion r = cong-by (const t) (≈-trans (X-shift (toList r))
  (≈-trans (≈-sym (to (M.undo-step h (0# ∷ r))))
  (≈-trans (restore-sem h t (shiftᶜ r))
  (+-cong ≈-refl (≈-sym (≈-trans (*-comm f (const t))
    (≈-trans (+-cong (≈-refl {t · f}) (≈-sym (split L.[]))) (+-identityʳₚ (t · f)))))))))
  where
  t = M.top (0# ∷ r)
  to : ∀ {n} {u v : Vec Carrier n} → u ≋ v → toList u ≈ₚ toList v
  to [] = ≈-refl
  to (x ∷ xs) = cons-cong x (to xs)
