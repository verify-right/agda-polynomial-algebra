{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (Monoid)

-- Finite sums in a monoid over Fin (m + n), by blocks, and over Fin (m * n),
-- by pairs. Order of the terms is kept, so commutativity is not needed.
module Algebra.FinSumBlocks {c ℓ} (M : Monoid c ℓ) where

open import Data.Fin.Base using (Fin; zero; suc; combine; _↑ˡ_; _↑ʳ_)
open import Data.Nat.Base using (zero; suc; _+_; _*_)

open Monoid M
open import Algebra.Properties.Monoid.Sum M using (sum)

sum-+ : ∀ m n (f : Fin (m + n) → Carrier) →
  sum f ≈ sum (λ i → f (i ↑ˡ n)) ∙ sum (λ j → f (m ↑ʳ j))
sum-+ zero    n f = sym (identityˡ _)
sum-+ (suc m) n f = trans (∙-congˡ (sum-+ m n (λ i → f (suc i)))) (sym (assoc _ _ _))

sum-* : ∀ m n (f : Fin (m * n) → Carrier) →
  sum f ≈ sum {m} (λ i → sum {n} (λ j → f (combine i j)))
sum-* zero    n f = refl
sum-* (suc m) n f = trans (sum-+ n (m * n) f) (∙-congˡ (sum-* m n (λ x → f (n ↑ʳ x))))
