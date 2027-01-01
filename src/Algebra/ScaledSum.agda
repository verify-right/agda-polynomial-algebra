{-# OPTIONS --safe --without-K #-}
-- Finite sums in a commutative monoid, scaled by natural numbers.
--
--   `×-sum`   : a × Σₖ f k ≈ Σₖ (a × f k);
--   `sum-×`   : (Σₖ f k) × x ≈ Σₖ (f k × x), for f : Fin n → ℕ;
--   `sum-trunc`: a sum over Fin (m + d) whose terms vanish from index m on equals the sum over Fin m.
-- These move natural-number multiplicities between the index side and the value side of a double count.
open import Algebra.Bundles using (CommutativeMonoid)
module Algebra.ScaledSum {c ℓ} (M : CommutativeMonoid c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ)
open import Function.Base using (_∘_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (subst)
open import Algebra.Properties.Monoid.Sum ℕP.+-0-monoid using () renaming (sum to sumℕ)
open CommutativeMonoid M renaming (_∙_ to _+_; ε to 0#; ∙-cong to +-cong; ∙-congˡ to +-congˡ;
  identityˡ to +-identityˡ; identityʳ to +-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum M using (sum)
open import Algebra.Properties.CommutativeMonoid.Mult M using (×-distrib-+)
open import Algebra.Properties.Monoid.Mult monoid using (_×_; ×-homo-+; ×-homo-0; ×-congʳ)
open import Algebra.FinSumSupport monoid using (sum-zeros)
open import Relation.Binary.Reasoning.Setoid setoid

×-sum : ∀ {n} a (f : Fin n → Carrier) → a × sum f ≈ sum (λ k → a × f k)
×-sum {zero} a f = ×-zero a
  where
  ×-zero : ∀ a → a × 0# ≈ 0#
  ×-zero zero = refl
  ×-zero (suc a) = trans (+-identityˡ _) (×-zero a)
×-sum {suc n} a f = trans (×-distrib-+ _ _ a) (+-congˡ (×-sum a (f ∘ Fin.suc)))
  where import Data.Fin.Base as Fin

sum-× : ∀ {n} (f : Fin n → ℕ) x → sumℕ f × x ≈ sum (λ k → f k × x)
sum-× {zero} f x = ×-homo-0 x
sum-× {suc n} f x = trans (×-homo-+ x (f Fin.zero) (sumℕ (f ∘ Fin.suc))) (+-congˡ (sum-× (f ∘ Fin.suc) x))
  where import Data.Fin.Base as Fin

sum-trunc : ∀ m d (f : ℕ → Carrier) → (∀ k → m ≤ k → f k ≈ 0#) →
  sum {m ℕ.+ d} (λ k → f (toℕ k)) ≈ sum {m} (λ k → f (toℕ k))
sum-trunc zero d f z = sum-zeros {n = d} (λ k → f (toℕ k)) (λ k → z (toℕ k) ℕ.z≤n)
sum-trunc (suc m) d f z = +-cong refl (sum-trunc m d (f ∘ suc) (λ k le → z (suc k) (ℕ.s≤s le)))

sum-trunc≤ : ∀ n m (f : ℕ → Carrier) → m ≤ n → (∀ k → m ≤ k → f k ≈ 0#) →
  sum {n} (λ k → f (toℕ k)) ≈ sum {m} (λ k → f (toℕ k))
sum-trunc≤ n m f le z with ℕP.m≤n⇒∃[o]m+o≡n le
... | d , eq = subst (λ x → sum {x} (λ k → f (toℕ k)) ≈ sum {m} (λ k → f (toℕ k))) eq (sum-trunc m d f z)
