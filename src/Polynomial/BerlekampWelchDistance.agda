{-# OPTIONS --safe --cubical-compatible #-}
-- Counting correct and erroneous evaluations for Welch–Berlekamp decoding.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
module Polynomial.BerlekampWelchDistance {c ℓ} (R : CommutativeRing c ℓ)
  (equal? : Decidable (CommutativeRing._≈_ R)) where

import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.List.Base using ([]; _∷_; filter; length)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Polynomial.Dense R using (Poly; eval)
open import Polynomial.BatchEvaluation R using (Claims)
import Polynomial.BerlekampWelch R as BW
module B = BW.Construct equal?

-- Correct claims and the already constructed error list partition the input.
good : ∀ {d} → Poly d → Claims → Claims
good p = filter (λ q → equal? (eval p (proj₁ q)) (proj₂ q))

partition-length : ∀ {d} (p : Poly d) cs → length (good p cs) N.+ length (B.errors p cs) ≡ length cs
partition-length p [] = refl
partition-length p ((x , y) ∷ cs) with equal? (eval p x) y
... | yes _ = cong N.suc (partition-length p cs)
... | no _ = trans (NP.+-suc (length (good p cs)) (length (B.errors p cs))) (cong N.suc (partition-length p cs))

-- At most e errors among n > d+2e claims leave more than d+e
-- correct claims, enough for the root bound on Q−pE.
enough-good : ∀ {d} (p : Poly d) cs e → length (B.errors p cs) N.≤ e →
  (d N.+ e) N.+ e N.< length cs → d N.+ e N.< length (good p cs)
enough-good {d} p cs e errors≤e many = NP.+-cancelʳ-< bad (d N.+ e) good-count
  (subst ((d N.+ e N.+ bad) N.<_) (sym (partition-length p cs))
    (NP.≤-<-trans (NP.+-monoʳ-≤ (d N.+ e) errors≤e) many))
  where
  bad = length (B.errors p cs)
  good-count = length (good p cs)

-- Filter preserves the distinct evaluation points and every interpolation
-- equation. Thus the usual distance condition supplies the root count.
module Recovery (no-zero-divisors : ∀ a b → CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.0# R) →
  CommutativeRing._≈_ R a (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R b (CommutativeRing.0# R)) where
  open CommutativeRing R using (_≈_; _*_; 0#; *-cong) renaming (trans to ≈-trans; sym to ≈-sym; refl to ≈-refl)
  open import Data.List.Base using (map)
  import Data.List.Properties as LP
  open import Data.List.Relation.Unary.All as All using (All)
  import Data.List.Relation.Unary.All.Properties as AP
  import Data.List.Relation.Unary.AllPairs.Properties as PP
  import Polynomial.Roots R as Roots
  import Polynomial.BerlekampWelchUniqueness R as Unique
  open import Polynomial.Dense R using (addP; negP; mulP)
  module U = Unique.Unique (λ a → equal? a 0#) no-zero-divisors

  product-unique : ∀ {d e} (q : Poly (d N.+ e)) (p : Poly d) (locator : Poly e)
    (cs : Claims) → Roots.Distinct (map proj₁ cs) →
    All (λ c′ → eval q (proj₁ c′) ≈ proj₂ c′ * eval locator (proj₁ c′)) cs →
    length (B.errors p cs) N.≤ e → (d N.+ e) N.+ e N.< length cs →
    Roots.Zero (addP q (negP (mulP p locator)))
  product-unique {d} {e} q p locator cs distinct equations errors≤e many =
    U.difference-zero q p locator selected selected-distinct selected-agreements selected-many
    where
    decision = λ c′ → equal? (eval p (proj₁ c′)) (proj₂ c′)
    selected = map proj₁ (good p cs)
    selected-distinct : Roots.Distinct selected
    selected-distinct = PP.map⁺ (PP.filter⁺ decision (PP.map⁻ distinct))
    selected-agreements : All (λ x → eval q x ≈ eval p x * eval locator x) selected
    selected-agreements = AP.map⁺ (All.zipWith combine
      (AP.filter⁺ decision equations , AP.all-filter decision cs))
      where
      combine : ∀ {c′} → (eval q (proj₁ c′) ≈ proj₂ c′ * eval locator (proj₁ c′)) ×
        (eval p (proj₁ c′) ≈ proj₂ c′) → eval q (proj₁ c′) ≈ eval p (proj₁ c′) * eval locator (proj₁ c′)
      combine (equation , correct) = ≈-trans equation (*-cong (≈-sym correct) ≈-refl)
    selected-many : d N.+ e N.< length selected
    selected-many = subst (d N.+ e N.<_) (sym (LP.length-map proj₁ (good p cs))) (enough-good p cs e errors≤e many)
