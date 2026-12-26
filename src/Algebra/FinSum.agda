{-# OPTIONS --safe --without-K #-}
-- Laws of sums and products over Fin n, stated for `foldr` on functional vectors. The standard
-- library `sum` is such a fold, so the laws apply to it directly.
--
-- `related` is the relational parametricity of foldr (Wadler, "Theorems for free!", 1989, §3): if
-- the start values are related and the operations preserve the relation, the results are related.
-- It is `foldr-cong` of the standard library with one relation. The other laws are instances:
--   S a b = φ a ≈ b   a homomorphism commutes with sums  (hom)
--   S a b = P a       a closed property holds for sums   (closed)
--   S a b = a ≤ b     sums are monotone                  (related itself)
module Algebra.FinSum where

open import Algebra.Bundles using (Monoid)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Functional using (foldr)
open import Data.Vec.Functional.Relation.Binary.Pointwise.Properties using (foldr-cong)
open import Level using (Level)

private
  variable
    a b c ℓ r : Level
    A : Set a
    B : Set b

module _ {_∙_ : A → A → A} {ε : A} where

  related : {_∘_ : B → B → B} {η : B} (S : A → B → Set r) →
    (∀ {x y p q} → S x y → S p q → S (x ∙ p) (y ∘ q)) → S ε η →
    ∀ {n} {f : Fin n → A} {g : Fin n → B} → (∀ i → S (f i) (g i)) → S (foldr _∙_ ε f) (foldr _∘_ η g)
  related S step start = foldr-cong {R = S} {S = S} step start

  closed : (P : A → Set r) → (∀ {x p} → P x → P p → P (x ∙ p)) → P ε →
    ∀ {n} {f : Fin n → A} → (∀ i → P (f i)) → P (foldr _∙_ ε f)
  closed P step start {f = f} h = related {_∘_ = _∙_} {ε} (λ x _ → P x) step start {g = f} h

  -- No law of the source operation is needed.
  hom : (N : Monoid c ℓ) (open Monoid N using (Carrier; _≈_) renaming (_∙_ to _∘_; ε to η)) (φ : A → Carrier) →
    (∀ x y → φ (x ∙ y) ≈ φ x ∘ φ y) → φ ε ≈ η →
    ∀ {n} (f : Fin n → A) → φ (foldr _∙_ ε f) ≈ foldr _∘_ η (λ i → φ (f i))
  hom N φ φ-∙ φ-ε f = related (λ x y → φ x ≈ y) (λ p q → trans (φ-∙ _ _) (∙-cong p q)) φ-ε {f = f} {g = λ i → φ (f i)} (λ _ → refl)
    where open Monoid N
