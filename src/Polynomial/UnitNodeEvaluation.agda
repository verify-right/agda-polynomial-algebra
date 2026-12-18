{-# OPTIONS --safe --without-K #-}
-- Evaluation at unit-separated nodes: surjective, and injective below the number of nodes.
--
-- For d = |ps| nodes with invertible pairwise differences (over a field: distinct nodes):
--   * `surjective`: every table of values is taken by a polynomial of degree < d + k (the interpolant of
--     `UnitNodeInterpolation.interp`);
--   * `difference-vanishes`: two polynomials taking the same values differ by one vanishing at the nodes;
--   * `unique`: below degree d, the polynomial is determined by its values (`UnitNodeVanishing.zero-of-values`).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.UnitNodeEvaluation {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R using (Poly; _≈ₚ_; coeffs; coeff; coeff-+; coeff-·; eval; eval-+; eval-·; _+ₚ_; _·_)
open import Polynomial.UnitNodeVanishing R using (Sep; Lt; zero-of-values)
open import Polynomial.UnitNodeInterpolation R using (interp; Datum; nodes; Fits; Lt-+; Lt-·; Lt-mono)
open CommutativeRing R using (ring; _≈_; _+_; _*_; -_; 0#; 1#; refl; sym; trans; +-cong; +-congˡ; -‿cong; -‿inverseʳ)
open import Algebra.Properties.Ring ring using (-1*x≈-x; x∙y⁻¹≈ε⇒x≈y)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; length; map)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡

surjective : ∀ ps → Sep (nodes ps) → ∀ k → Σ Poly λ P → Lt (length ps ℕ.+ k) P × Fits P ps
surjective ps sep k with interp ps sep
... | P , lt , fit = P , Lt-mono {p = P} (NP.m≤m+n (length ps) k) lt , fit

difference : Poly → Poly → Poly
difference p q = p +ₚ ((- 1#) · q)

eval-difference : ∀ p q x → eval (difference p q) x ≈ eval p x + - eval q x
eval-difference p q x = trans (eval-+ p ((- 1#) · q) x) (+-congˡ (trans (eval-· (- 1#) q x) (-1*x≈-x _)))

difference-vanishes : ∀ p q ps → Fits p ps → Fits q ps → All (λ a → eval (difference p q) a ≈ 0#) (nodes ps)
difference-vanishes p q ps fp fq = AllP.map⁺ (go ps fp fq)
  where
  go : ∀ ps → Fits p ps → Fits q ps → All (λ d → eval (difference p q) (proj₁ d) ≈ 0#) ps
  go [] [] [] = []
  go (d ∷ ps) (e ∷ es) (f ∷ fs) =
    trans (eval-difference p q (proj₁ d)) (trans (+-cong e (-‿cong f)) (-‿inverseʳ _)) ∷ go ps es fs

unique : ∀ ps → Sep (nodes ps) → ∀ p q → Lt (length ps) p → Lt (length ps) q → Fits p ps → Fits q ps → p ≈ₚ q
unique ps sep p q lp lq fp fq = coeffs λ n → x∙y⁻¹≈ε⇒x≈y _ _ (trans (+-congˡ (sym (-1*x≈-x _)))
  (trans (+-congˡ (sym (coeff-· (- 1#) q n))) (trans (sym (coeff-+ p ((- 1#) · q) n)) (_≈ₚ_.at zero n))))
  where
  lt : Lt (length (nodes ps)) (difference p q)
  lt = ≡.subst (λ m → Lt m (difference p q)) (≡.sym (LP.length-map proj₁ ps))
    (Lt-+ {p = p} {q = (- 1#) · q} lp (Lt-· (- 1#) {q} lq))
  zero : difference p q ≈ₚ []
  zero = zero-of-values (nodes ps) sep (difference p q) lt (difference-vanishes p q ps fp fq)
