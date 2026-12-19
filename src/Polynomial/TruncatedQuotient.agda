{-# OPTIONS --safe --without-K #-}
-- Coordinates on the cyclic module K[X]/(Xⁿ) / (a).
--
-- Two series p, q are congruent modulo the ideal (a) of R = K[X]/(Xⁿ) when p = q + a·x for some x. This holds
-- exactly when p and q have the same first `val n a` coefficients. So the map p ↦ (p₀,…,p_{val a − 1}) is a
-- K-linear isomorphism of R/(a) with K^(val a), and R/(a) has K-dimension val a.
-- Proof. (⇒) a·x has valuation ≥ val a, so its low coefficients vanish. (⇐) `span` writes p − q = a·x + r with r
-- supported at indices ≥ val a; by hypothesis the low coefficients of p − q and of a·x vanish, so r ≈ 0 modulo
-- the high indices only, and p = q + a·x coefficientwise.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV §9 and Chapter III §7.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; _<_)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Data.Nat.Properties as NP
module Polynomial.TruncatedQuotient {c ℓ} (R : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ R a (CommutativeRing.0# R)) → ∃ λ b → CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.1# R))
  where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; -_; refl; sym; trans; +-identityˡ; +-identityʳ)
  renaming (+-cong to +ᴿ-cong)
import Polynomial.ListRing R as B
open B using (Poly; coeff; _+ₚ_; _*ₚ_; -ₚ_; coeff-+; coeff-neg)
open import Polynomial.ListTruncated R using (_≈[_]_; low; agree; refl′)
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; :-_)
open import Polynomial.TruncatedChain R zero? inv using (val; val≤; val-div⁻; below-val; Span; span)

-- Coefficients of a·x below val a vanish.
low-vanish : ∀ n a x i → i < val n a → coeff (a *ₚ x) i ≈ 0#
low-vanish n a x i lt = below-val n (a *ₚ x) i (NP.<-≤-trans lt (val-div⁻ n a (a *ₚ x) (x , refl′)))

coords-⇒ : ∀ n a p q x → p ≈[ n ] (q +ₚ (a *ₚ x)) → ∀ i → i < val n a → coeff p i ≈ coeff q i
coords-⇒ n a p q x e i lt =
  trans (low e i (NP.<-≤-trans lt (val≤ n a)))
    (trans (coeff-+ q (a *ₚ x) i) (trans (+ᴿ-cong refl (low-vanish n a x i lt)) (+-identityʳ _)))

private
  cancel : ∀ u v w → u + (- v) ≈ w → u ≈ v + w
  cancel u v w h = trans (sym (solve 2 (λ u v → v :+ (u :+ (:- v)) := u) refl u v))
    (+ᴿ-cong refl h)

coords-⇐ : ∀ n a p q → (∀ i → i < val n a → coeff p i ≈ coeff q i) → ∃ λ x → p ≈[ n ] (q +ₚ (a *ₚ x))
coords-⇐ n a p q h with span n a (p +ₚ (-ₚ q))
... | x , r , e , van = x , agree go
  where
  go : ∀ i → i < n → coeff p i ≈ coeff (q +ₚ (a *ₚ x)) i
  go i lt with i NP.<? val n a
  ... | yes below = trans (h i below)
      (trans (sym (+-identityʳ _)) (trans (+ᴿ-cong refl (sym (low-vanish n a x i below))) (sym (coeff-+ q (a *ₚ x) i))))
  ... | no ¬below = trans (cancel _ _ _ step) (sym (coeff-+ q (a *ₚ x) i))
    where
    high : val n a ℕ.≤ i
    high = NP.≮⇒≥ ¬below
    step : coeff p i + (- coeff q i) ≈ coeff (a *ₚ x) i
    step = trans (+ᴿ-cong refl (sym (coeff-neg q i)))
      (trans (sym (coeff-+ p (-ₚ q) i))
        (trans (low e i lt)
          (trans (coeff-+ (a *ₚ x) r i) (trans (+ᴿ-cong refl (van i high)) (+-identityʳ _)))))
