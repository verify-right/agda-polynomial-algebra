{-# OPTIONS --safe --without-K #-}
-- Finite coefficient sequences over a monoid A, written additively.
--
-- A sequence is a list of coefficients, lowest degree first. Two lists are equal (`_≈ₚ_`) when all their
-- coefficients are equal in A; trailing zeros are irrelevant. Sequences form a monoid under the coefficientwise sum
-- `_+ₚ_`. No multiplication is used: products are added in `Polynomial.ListRing`, maps out of sequences are
-- characterised in `Polynomial.Elimination`.
open import Algebra.Bundles using (Monoid)
module Polynomial.Coefficients {c ℓ} (A : Monoid c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open Monoid A using (Carrier; _≈_; refl; sym; trans; identityˡ; identityʳ; assoc)
  renaming (_∙_ to _+_; ε to 0#; ∙-cong to +ᴬ-cong)

Poly : Set c
Poly = List Carrier

------------------------------------------------------------------------
-- Coefficients and equality.

coeff : Poly → ℕ → Carrier
coeff [] n = 0#
coeff (a ∷ p) zero = a
coeff (a ∷ p) (suc n) = coeff p n

infix 4 _≈ₚ_
record _≈ₚ_ (p q : Poly) : Set ℓ where
  constructor coeffs
  field at : ∀ n → coeff p n ≈ coeff q n
open _≈ₚ_ public

≈-refl : ∀ {p} → p ≈ₚ p
≈-refl = coeffs λ n → refl

≈-sym : ∀ {p q} → p ≈ₚ q → q ≈ₚ p
≈-sym e = coeffs λ n → sym (at e n)

≈-trans : ∀ {p q r} → p ≈ₚ q → q ≈ₚ r → p ≈ₚ r
≈-trans e f = coeffs λ n → trans (at e n) (at f n)

-- A list is determined up to ≈ₚ by its head and tail coefficients.
hd : Poly → Carrier
hd p = coeff p zero

tl : Poly → Poly
tl [] = []
tl (a ∷ p) = p

coeff-tl : ∀ p n → coeff (tl p) n ≈ coeff p (suc n)
coeff-tl [] n = refl
coeff-tl (a ∷ p) n = refl

cons-cong : ∀ {a b p q} → a ≈ b → p ≈ₚ q → (a ∷ p) ≈ₚ (b ∷ q)
cons-cong {a} {b} {p} {q} e f = coeffs go
  where
  go : ∀ n → coeff (a ∷ p) n ≈ coeff (b ∷ q) n
  go zero = e
  go (suc n) = at f n

-- Head and tail of an equality.
≈-head : ∀ {a b p q} → (a ∷ p) ≈ₚ (b ∷ q) → a ≈ b
≈-head e = at e zero

≈-tail : ∀ {a b p q} → (a ∷ p) ≈ₚ (b ∷ q) → p ≈ₚ q
≈-tail e = coeffs λ n → at e (suc n)

-- p ≈ₚ hd p ∷ tl p.
split : ∀ p → p ≈ₚ (hd p ∷ tl p)
split [] = coeffs go
  where
  go : ∀ n → coeff [] n ≈ coeff (0# ∷ []) n
  go zero = refl
  go (suc n) = refl
split (a ∷ p) = ≈-refl

------------------------------------------------------------------------
-- Sum.

infixl 6 _+ₚ_
_+ₚ_ : Poly → Poly → Poly
[] +ₚ q = q
(a ∷ p) +ₚ [] = a ∷ p
(a ∷ p) +ₚ (b ∷ q) = (a + b) ∷ (p +ₚ q)

coeff-+ : ∀ p q n → coeff (p +ₚ q) n ≈ coeff p n + coeff q n
coeff-+ [] q n = sym (identityˡ _)
coeff-+ (a ∷ p) [] n = sym (identityʳ _)
coeff-+ (a ∷ p) (b ∷ q) zero = refl
coeff-+ (a ∷ p) (b ∷ q) (suc n) = coeff-+ p q n

+-cong : ∀ {p p′ q q′} → p ≈ₚ p′ → q ≈ₚ q′ → p +ₚ q ≈ₚ p′ +ₚ q′
+-cong {p} {p′} {q} {q′} e f = coeffs λ n →
  trans (coeff-+ p q n) (trans (+ᴬ-cong (at e n) (at f n)) (sym (coeff-+ p′ q′ n)))

+-assoc : ∀ p q r → (p +ₚ q) +ₚ r ≈ₚ p +ₚ (q +ₚ r)
+-assoc p q r = coeffs λ n → trans (coeff-+ (p +ₚ q) r n) (trans (+ᴬ-cong (coeff-+ p q n) refl)
  (trans (assoc _ _ _)
  (trans (+ᴬ-cong refl (sym (coeff-+ q r n))) (sym (coeff-+ p (q +ₚ r) n)))))

+-identityʳₚ : ∀ p → p +ₚ [] ≈ₚ p
+-identityʳₚ p = coeffs λ n → trans (coeff-+ p [] n) (identityʳ _)
