{-# OPTIONS --safe --without-K #-}
-- The universal property of the fibre fold in an idempotent commutative monoid.
--
-- Order M by x ≤ y when x = x ∙ y, so that ∙ is the meet and ε the top. Then
--   (∀ j → a j ≤ push f w j)  ⇔  (∀ i → a (f i) ≤ w i)          (`adjunction`),
-- that is, push f is right adjoint to a ↦ a ∘ f. Between ordered sets this is the
-- right Kan extension along f. In the opposite order ∙ is the join, push f is left
-- adjoint, and the same statement is the left Kan extension. For truth values the
-- two are ∀ and ∃ along f.
-- Reference: F. W. Lawvere, "Adjointness in foundations", Dialectica 23 (1969)
-- (quantifiers as adjoints to substitution).
open import Algebra.Bundles using (IdempotentCommutativeMonoid)
module Algebra.FibreFold.Adjunction {c ℓ} (M : IdempotentCommutativeMonoid c ℓ) where

open IdempotentCommutativeMonoid M
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Algebra.Properties.CommutativeMonoid.Sum commutativeMonoid using (sum)
open import Algebra.FinSum using (closed)
open import Algebra.FibreFold commutativeMonoid using (when; push)

infix 4 _≤_
_≤_ : Carrier → Carrier → Set ℓ
x ≤ y = x ≈ x ∙ y

private variable
  n m : ℕ
  x y z : Carrier

≤-ε : x ≤ ε
≤-ε = sym (identityʳ _)

≤-∙ : x ≤ y → x ≤ z → x ≤ y ∙ z
≤-∙ p q = trans q (trans (∙-congʳ p) (assoc _ _ _))

≤-∙ˡ : x ≤ y ∙ z → x ≤ y
≤-∙ˡ {y = y} p = trans p (trans (∙-congˡ (trans (∙-congʳ (sym (idem y))) (trans (assoc _ _ _) (comm _ _))))
  (trans (sym (assoc _ _ _)) (∙-congʳ (sym p))))

≤-∙ʳ : x ≤ y ∙ z → x ≤ z
≤-∙ʳ p = ≤-∙ˡ (trans p (∙-congˡ (comm _ _)))

≤-sum : ∀ {g : Fin n → Carrier} → (∀ i → x ≤ g i) → x ≤ sum g
≤-sum {x = x} {g} = closed (x ≤_) ≤-∙ ≤-ε {f = g}

sum-≤ : ∀ {g : Fin n → Carrier} → x ≤ sum g → ∀ i → x ≤ g i
sum-≤ p zero    = ≤-∙ˡ p
sum-≤ p (suc i) = sum-≤ (≤-∙ʳ p) i

adjunction : ∀ (f : Fin n → Fin m) (a : Fin m → Carrier) (w : Fin n → Carrier) →
  (∀ j → a j ≤ push f w j) ⇔ (∀ i → a (f i) ≤ w i)
adjunction f a w = mk⇔ (λ p i → at-image i (sum-≤ (p (f i)) i)) (λ q j → ≤-sum (term q j))
  where
  at-image : ∀ i → a (f i) ≤ when (does (f i ≟ f i)) (w i) → a (f i) ≤ w i
  at-image i p with f i ≟ f i
  ... | yes _ = p
  ... | no ≢  = ⊥-elim (≢ E.refl)
  term : (∀ i → a (f i) ≤ w i) → ∀ j i → a j ≤ when (does (f i ≟ j)) (w i)
  term q j i with f i ≟ j
  ... | yes E.refl = q i
  ... | no _       = ≤-ε
