{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (Monoid)

-- Finite sums whose terms vanish, everywhere or away from one index.
module Algebra.FinSumSupport {c ℓ} (M : Monoid c ℓ) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (suc-injective)
open import Data.Nat.Base using (ℕ; suc)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality.Core using (_≢_)

open Monoid M
open import Algebra.Properties.Monoid.Sum M using (sum)
import Algebra.FinSum as FinSum

private variable n : ℕ

sum-zeros : (f : Fin n → Carrier) → (∀ i → f i ≈ ε) → sum f ≈ ε
sum-zeros f = FinSum.closed (_≈ ε) (λ p q → trans (∙-cong p q) (identityˡ ε)) refl

sum-single : (f : Fin n → Carrier) (i : Fin n) → (∀ j → j ≢ i → f j ≈ ε) → sum f ≈ f i
sum-single f zero off =
  trans (∙-congˡ (sum-zeros (f ∘ suc) (λ j → off (suc j) λ ()))) (identityʳ _)
sum-single f (suc i) off =
  trans (∙-cong (off zero λ ()) (sum-single (f ∘ suc) i (λ j ne → off (suc j) (ne ∘ suc-injective))))
        (identityˡ _)
