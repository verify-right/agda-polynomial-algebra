{-# OPTIONS --safe --cubical-compatible #-}
-- Polynomials as coefficient vectors, lowest degree first.
-- A vector of length n represents a polynomial of degree below n;
-- trailing zero coefficients are kept, so equality is coefficientwise.
open import Algebra.Bundles using (Semiring)
module Polynomial.Vector {c ℓ} (R : Semiring c ℓ) where

open Semiring R
open import Data.Nat.Base using (suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; lookup; foldr′)
open import Algebra.Definitions.RawSemiring rawSemiring public using (_^_)

-- Horner evaluation is the fold of the coefficient vector.
eval : ∀ {n} → Vec Carrier n → Carrier → Carrier
eval as x = foldr′ (λ a acc → a + x * acc) 0# as

-- Coefficientwise equality.
infix 4 _≈ᵖ_
_≈ᵖ_ : ∀ {n} → Vec Carrier n → Vec Carrier n → Set ℓ
as ≈ᵖ bs = ∀ i → lookup as i ≈ lookup bs i

eval-cong : ∀ {n} (as bs : Vec Carrier n) → as ≈ᵖ bs → ∀ x → eval as x ≈ eval bs x
eval-cong [] [] h x = refl
eval-cong (a ∷ as) (b ∷ bs) h x =
  +-cong (h F.zero) (*-cong refl (eval-cong as bs (λ i → h (F.suc i)) x))

-- Appending a block of coefficients shifts it by X^m.
eval-append : ∀ {m n} (as : Vec Carrier m) (bs : Vec Carrier n) x →
  eval (as ++ bs) x ≈ eval as x + (x ^ m) * eval bs x
eval-append [] bs x = sym (trans (+-identityˡ (1# * eval bs x)) (*-identityˡ (eval bs x)))
eval-append {suc m} (a ∷ as) bs x =
  trans (+-cong refl (*-cong refl (eval-append as bs x)))
  (trans (+-cong refl (distribˡ x (eval as x) ((x ^ m) * eval bs x)))
  (trans (sym (+-assoc a (x * eval as x) (x * ((x ^ m) * eval bs x))))
    (+-cong refl (sym (*-assoc x (x ^ m) (eval bs x))))))
