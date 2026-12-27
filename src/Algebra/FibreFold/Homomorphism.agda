{-# OPTIONS --safe --without-K #-}
-- Fibre folds and homomorphisms of commutative monoids.
--
-- Let h j : M → N be a homomorphism for every j. Then
--   h j (push f w j) = push f (λ i → h (f i) (w i)) j            (`natural`)
--   Σ_j h j (push f w j) = Σ_i h (f i) (w i)                    (`regroup`)
-- With h j x = x · g j these are the projection formula and the change of
-- variables for fibre sums. With h j x = xᵉ, e = e j, `Algebra.FibreFold.Power` says
--   ∏_j (∏_{f i = j} w i)^(e j) = ∏_i (w i)^(e (f i)).
open import Algebra.Bundles using (CommutativeMonoid)
module Algebra.FibreFold.Homomorphism {a b c ℓ} (M : CommutativeMonoid a b) (N : CommutativeMonoid c ℓ) where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as E using ()
open import Algebra.FinSum using (hom)
import Algebra.FibreFold as Fold
import Algebra.Properties.CommutativeMonoid.Sum as Sum

private
  module M = CommutativeMonoid M
  module N = CommutativeMonoid N
  module F = Fold M
  module G = Fold N
  module S = Sum N

module _ {n m : ℕ} (h : Fin m → M.Carrier → N.Carrier)
         (h-∙ : ∀ j x y → h j (x M.∙ y) N.≈ h j x N.∙ h j y) (h-ε : ∀ j → h j M.ε N.≈ N.ε) where

  natural : ∀ (f : Fin n → Fin m) w j → h j (F.push f w j) N.≈ G.push f (λ i → h (f i) (w i)) j
  natural f w j = N.trans (hom N.monoid (h j) (h-∙ j) (h-ε j) (λ i → F.when (does (f i ≟ j)) (w i))) (S.sum-cong-≋ {n} term)
    where
    term : ∀ i → h j (F.when (does (f i ≟ j)) (w i)) N.≈ G.when (does (f i ≟ j)) (h (f i) (w i))
    term i with f i ≟ j
    ... | yes E.refl = N.refl
    ... | no _       = h-ε j

  regroup : ∀ (f : Fin n → Fin m) w → S.sum (λ j → h j (F.push f w j)) N.≈ S.sum (λ i → h (f i) (w i))
  regroup f w = N.trans (S.sum-cong-≋ {m} (natural f w)) (G.push-total f (λ i → h (f i) (w i)))
