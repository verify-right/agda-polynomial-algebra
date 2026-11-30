{-# OPTIONS --safe --cubical-compatible #-}
-- Synthetic division by X - r and the remainder theorem, without inverses.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Division {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (suc)
open import Data.Vec.Base using (Vec; []; _∷_; tail)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mul
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Vector semiring public

-- Coefficients of the quotient of p by X - r, low degree first: the
-- partial Horner values of p at r.
slopes : ∀ {n} → Vec Carrier n → Carrier → Vec Carrier n
slopes [] r = []
slopes (b ∷ bs) r = eval (b ∷ bs) r ∷ slopes bs r

private
  restore : ∀ x r → r + (x - r) ≈ x
  restore x r = trans (Add.x∙yz≈y∙xz r x (- r))
    (trans (+-cong refl (-‿inverseʳ r)) (+-identityʳ x))

  division-base : ∀ a r x → a + x * 0# ≈ (a + r * 0#) + (x - r) * 0#
  division-base a r x = trans (trans (+-cong refl (zeroʳ x)) (+-identityʳ a)) (sym
    (trans (+-cong (trans (+-cong refl (zeroʳ r)) (+-identityʳ a)) (zeroʳ (x - r)))
      (+-identityʳ a)))

  division-step : ∀ a b s r x →
    a + x * (b + (x - r) * s) ≈ (a + r * b) + (x - r) * (b + x * s)
  division-step a b s r x = begin
    a + x * (b + (x - r) * s)                 ≈⟨ +-cong refl (distribˡ x b _) ⟩
    a + (x * b + x * ((x - r) * s))           ≈⟨ +-cong refl (+-cong (*-cong (sym (restore x r)) refl)
                                                    (Mul.x∙yz≈y∙xz x (x - r) s)) ⟩
    a + ((r + (x - r)) * b + (x - r) * (x * s)) ≈⟨ +-cong refl (+-cong (distribʳ b r (x - r)) refl) ⟩
    a + ((r * b + (x - r) * b) + (x - r) * (x * s)) ≈⟨ +-cong refl (+-assoc (r * b) _ _) ⟩
    a + (r * b + ((x - r) * b + (x - r) * (x * s))) ≈⟨ sym (+-assoc a (r * b) _) ⟩
    (a + r * b) + ((x - r) * b + (x - r) * (x * s)) ≈⟨ +-cong refl (sym (distribˡ (x - r) b (x * s))) ⟩
    (a + r * b) + (x - r) * (b + x * s) ∎

-- Remainder theorem: p(x) = p(r) + (x - r) q(x), with q = slopes (tail p) r.
division : ∀ {n} (p : Vec Carrier (suc n)) r x →
  eval p x ≈ eval p r + (x - r) * eval (slopes (tail p) r) x
division (a ∷ []) r x = division-base a r x
division (a ∷ b ∷ bs) r x =
  trans (+-cong refl (*-cong refl (division (b ∷ bs) r x)))
    (division-step a (eval (b ∷ bs) r) (eval (slopes bs r) x) r x)
