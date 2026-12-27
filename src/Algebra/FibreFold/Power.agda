{-# OPTIONS --safe --without-K #-}
-- Multiples of fibre folds. Written multiplicatively,
--   ∏_j (∏_{f i = j} w i)^(e j) = ∏_i (w i)^(e (f i)).
open import Algebra.Bundles using (CommutativeMonoid)
module Algebra.FibreFold.Power {c ℓ} (M : CommutativeMonoid c ℓ) where

open CommutativeMonoid M
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Algebra.Properties.CommutativeMonoid.Sum M using (sum)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_; ×-distrib-+)
open import Algebra.FibreFold M using (push)
open import Algebra.FibreFold.Homomorphism M M using (regroup)

×-ε : ∀ e → e × ε ≈ ε
×-ε zero = refl
×-ε (suc e) = trans (identityˡ _) (×-ε e)

regroup-× : ∀ {n m} (f : Fin n → Fin m) (e : Fin m → ℕ) (w : Fin n → Carrier) →
  sum (λ j → e j × push f w j) ≈ sum (λ i → e (f i) × w i)
regroup-× f e = regroup (λ j x → e j × x) (λ j x y → ×-distrib-+ x y (e j)) (λ j → ×-ε (e j)) f
