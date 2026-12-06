{-# OPTIONS --safe --cubical-compatible #-}
-- Evaluation is linear in coefficient vectors over a commutative semiring.
open import Algebra.Bundles using (CommutativeSemiring)
module Polynomial.LinearCombination {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Polynomial.Vector semiring using (eval)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mul

combine : ∀ {n} → Carrier → Vec Carrier n → Vec Carrier n → Vec Carrier n
combine t = zipWith (λ a b → a + t * b)

eval-combine : ∀ {n} t (as bs : Vec Carrier n) x →
  eval (combine t as bs) x ≈ eval as x + t * eval bs x
eval-combine t [] [] x = sym (trans (+-cong refl (zeroʳ t)) (+-identityʳ 0#))
eval-combine t (a ∷ as) (b ∷ bs) x =
  trans (+-cong refl (*-cong refl (eval-combine t as bs x)))
  (trans (+-cong refl (distribˡ x (eval as x) (t * eval bs x)))
  (trans (Add.interchange a (t * b) (x * eval as x) (x * (t * eval bs x)))
    (+-cong refl (trans (+-cong refl (Mul.x∙yz≈y∙xz x t (eval bs x)))
      (sym (distribˡ t b (x * eval bs x)))))))
