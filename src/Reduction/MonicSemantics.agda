{-# OPTIONS --safe --without-K #-}
-- Monic composition is multiplication and addition in R[X].
-- For a monic H with lower coefficients h (H = h ++ [1] as a coefficient list, `monic h`),
--   `compose-sem`: compose h q r = q·H + r   in `Polynomial.ListRing` (coefficientwise, trailing zeros ignored).
-- With `Reduction.Univariate.witness` this turns the remainder into an ideal-membership statement F − F̄ = q·H.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.MonicSemantics {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; 1#; refl; sym; trans; +-identityʳ; *-identityʳ)
open import Data.Vec.Base using (Vec; []; _∷_; toList; head; tail)
open import Data.List.Base as L using (List)
import Polynomial.Monic R as M
open M using (compose; restore)
open import Polynomial.ListRing R
  using (Poly; _≈ₚ_; ≈-refl; ≈-sym; ≈-trans; cons-cong; _+ₚ_; _·_; _*ₚ_) renaming (+-assoc to +ₚ-assoc; +-comm to +ₚ-comm; +-cong to +ₚ-cong)

monic : ∀ {p} → Vec Carrier p → Poly
monic h = toList h L.++ (1# L.∷ L.[])

restore-sem : ∀ {p} (h : Vec Carrier p) a (r : Vec Carrier p) → toList (restore h a r) ≈ₚ (toList r +ₚ a · monic h)
restore-sem [] a [] = cons-cong (sym (*-identityʳ a)) ≈-refl
restore-sem (g ∷ gs) a (x ∷ xs) = cons-cong refl (restore-sem gs a xs)

private
  open import Data.Nat.Base using (suc)
  cons-split : ∀ {p} (s : Vec Carrier (suc p)) → toList s ≈ₚ (head s L.∷ toList (tail s))
  cons-split (x ∷ xs) = ≈-refl

  rearrange : ∀ (A B C : Poly) → (A +ₚ B) +ₚ C ≈ₚ (C +ₚ A) +ₚ B
  rearrange A B C = ≈-trans (+ₚ-comm (A +ₚ B) C) (≈-sym (+ₚ-assoc C A B))

compose-sem : ∀ {p n} (h : Vec Carrier p) (q : Vec Carrier n) (r : Vec Carrier p) →
  toList (compose h q r) ≈ₚ ((toList q *ₚ monic h) +ₚ toList r)
compose-sem h [] r = ≈-refl
compose-sem h (a ∷ q) r = ≈-sym (begin′)
  where
  s = restore h a r
  H = monic h
  -- ((a·H + (0 ∷ qH)) + r) ≈ (r + a·H) + (0 ∷ qH) ≈ s + (0 ∷ qH) ≈ head s ∷ (tail s + qH)
  step₁ : ((a · H +ₚ (0# L.∷ (toList q *ₚ H))) +ₚ toList r) ≈ₚ ((toList r +ₚ a · H) +ₚ (0# L.∷ (toList q *ₚ H)))
  step₁ = rearrange (a · H) (0# L.∷ (toList q *ₚ H)) (toList r)
  step₂ : ((toList r +ₚ a · H) +ₚ (0# L.∷ (toList q *ₚ H))) ≈ₚ ((head s L.∷ toList (tail s)) +ₚ (0# L.∷ (toList q *ₚ H)))
  step₂ = +ₚ-cong (≈-trans (≈-sym (restore-sem h a r)) (cons-split s)) ≈-refl
  step₃ : ((head s L.∷ toList (tail s)) +ₚ (0# L.∷ (toList q *ₚ H))) ≈ₚ (head s L.∷ ((toList q *ₚ H) +ₚ toList (tail s)))
  step₃ = cons-cong (+-identityʳ (head s)) (+ₚ-comm (toList (tail s)) (toList q *ₚ H))
  begin′ : ((a · H +ₚ (0# L.∷ (toList q *ₚ H))) +ₚ toList r) ≈ₚ toList (compose h (a ∷ q) r)
  begin′ = ≈-trans step₁ (≈-trans step₂ (≈-trans step₃ (cons-cong refl (≈-sym (compose-sem h q (tail s))))))
