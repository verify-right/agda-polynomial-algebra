{-# OPTIONS --safe --cubical-compatible #-}
-- Split a coefficient vector into even and odd powers for one FRI fold.
-- See Haböck, "A summary on the FRI low degree test",
-- https://eprint.iacr.org/2022/1216, §3.
open import Algebra.Bundles using (CommutativeSemiring)
module Polynomial.ParitySplit {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong)
open import Polynomial.Vector semiring using (eval)
import Algebra.Properties.CommutativeSemigroup as CS
module Add = CS +-commutativeSemigroup
module Mul = CS *-commutativeSemigroup
open import Relation.Binary.Reasoning.Setoid setoid

double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

even odd : ∀ {n} → Vec Carrier (double n) → Vec Carrier n
even {zero} [] = []
even {suc n} (a ∷ b ∷ as) = a ∷ even as
odd {zero} [] = []
odd {suc n} (a ∷ b ∷ as) = b ∷ odd as

interleave : ∀ {n} → Vec Carrier n → Vec Carrier n → Vec Carrier (double n)
interleave [] [] = []
interleave (a ∷ as) (b ∷ bs) = a ∷ b ∷ interleave as bs

-- Introduction and elimination compute in both directions.
interleave-split : ∀ {n} (as : Vec Carrier (double n)) → interleave (even as) (odd as) ≡ as
interleave-split {zero} [] = E.refl
interleave-split {suc n} (a ∷ b ∷ as) = cong (a ∷_) (cong (b ∷_) (interleave-split as))

even-interleave : ∀ {n} (as bs : Vec Carrier n) → even (interleave as bs) ≡ as
even-interleave [] [] = E.refl
even-interleave (a ∷ as) (b ∷ bs) = cong (a ∷_) (even-interleave as bs)

odd-interleave : ∀ {n} (as bs : Vec Carrier n) → odd (interleave as bs) ≡ bs
odd-interleave [] [] = E.refl
odd-interleave (a ∷ as) (b ∷ bs) = cong (b ∷_) (odd-interleave as bs)

-- f(x) = f_even(x²) + x f_odd(x²), with no division by two.
eval-split : ∀ {n} (as : Vec Carrier (double n)) x →
  eval as x ≈ eval (even as) (x * x) + x * eval (odd as) (x * x)
eval-split {zero} [] x = sym (trans (+-cong refl (zeroʳ x)) (+-identityʳ 0#))
eval-split {suc n} (a ∷ b ∷ as) x = begin
  a + x * (b + x * eval as x)
    ≈⟨ +-cong refl (*-cong refl (+-cong refl (*-cong refl (eval-split as x)))) ⟩
  a + x * (b + x * (e + x * o))
    ≈⟨ +-cong refl (distribˡ x b (x * (e + x * o))) ⟩
  a + (x * b + x * (x * (e + x * o)))
    ≈⟨ +-cong refl (+-cong refl (sym (*-assoc x x (e + x * o)))) ⟩
  a + (x * b + (x * x) * (e + x * o))
    ≈⟨ +-cong refl (+-cong refl (distribˡ (x * x) e (x * o))) ⟩
  a + (x * b + ((x * x) * e + (x * x) * (x * o)))
    ≈⟨ sym (+-assoc a (x * b) ((x * x) * e + (x * x) * (x * o))) ⟩
  (a + x * b) + ((x * x) * e + (x * x) * (x * o))
    ≈⟨ Add.interchange a (x * b) ((x * x) * e) ((x * x) * (x * o)) ⟩
  (a + (x * x) * e) + (x * b + (x * x) * (x * o))
    ≈⟨ +-cong refl (+-cong refl (sym (Mul.x∙yz≈y∙xz x (x * x) o))) ⟩
  (a + (x * x) * e) + (x * b + x * ((x * x) * o))
    ≈⟨ +-cong refl (sym (distribˡ x b ((x * x) * o))) ⟩
  (a + (x * x) * e) + x * (b + (x * x) * o) ∎
  where
  e = eval (even as) (x * x)
  o = eval (odd as) (x * x)
