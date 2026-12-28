{-# OPTIONS --safe --without-K #-}
-- Delete the chosen node a from the grid to obtain bs.
-- The corresponding Lagrange column has numerator Bprod bs and
-- denominator eval (Bprod bs) a. Only nonvanishing needs separation.
module Arithmetic.IntegerLagrangeBounds where

open import Data.Integer.Base as Z using (ℤ; ∣_∣; 0ℤ; 1ℤ)
import Data.Integer.Properties as IP
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n)
open import Data.Nat.Properties using (+-comm; ≤-trans; ≤-refl; ≤-reflexive; +-mono-≤; *-mono-≤)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; trans; sym)
open import Polynomial.ListRing IP.+-*-commutativeRing
  using (_*ₚ_; Poly; coeff; eval; eval-*; eval-const; coeff-*-cons; at; *-identityˡ)
open import Polynomial.ListTaylor IP.+-*-commutativeRing using (minus)
open import Polynomial.UnitNodeVanishing IP.+-*-commutativeRing using (eval-minus)
open import Polynomial.UnitNodeInterpolation IP.+-*-commutativeRing using (Bprod)

private
  mul : ∀ x y {m n} → ∣ x ∣ ≤ m → ∣ y ∣ ≤ n → ∣ x Z.* y ∣ ≤ m * n
  mul x y p q = ≤-trans (≤-reflexive (IP.abs-* x y)) (*-mono-≤ p q)

numerator-bound : ∀ m bs → All (λ b → ∣ b ∣ ≤ m) bs → ∀ k →
  ∣ coeff (Bprod bs) k ∣ ≤ suc m ^ length bs
numerator-bound m [] [] zero = ≤-refl
numerator-bound m [] [] (suc k) = z≤n
numerator-bound m (b ∷ bs) (h ∷ hs) k =
  ≤-trans (≤-reflexive (cong ∣_∣ (coeff-*-cons (Z.- b) (1ℤ ∷ []) (Bprod bs) k)))
    (≤-trans (IP.∣i+j∣≤∣i∣+∣j∣ (Z.- b Z.* coeff (Bprod bs) k) _)
      (≤-trans (+-mono-≤ (mul (Z.- b) (coeff (Bprod bs) k)
        (≤-trans (≤-reflexive (IP.∣-i∣≡∣i∣ b)) h) (ih k)) (shift k))
        (≤-reflexive (+-comm (m * H) H))))
  where
  H = suc m ^ length bs
  ih : ∀ i → ∣ coeff (Bprod bs) i ∣ ≤ H
  ih = numerator-bound m bs hs
  shift : ∀ i → ∣ coeff (0ℤ ∷ ((1ℤ ∷ []) *ₚ Bprod bs)) i ∣ ≤ H
  shift zero = z≤n
  shift (suc i) = ≤-trans (≤-reflexive (cong ∣_∣ (at (*-identityˡ (Bprod bs)) i))) (ih i)

private
  step : ∀ a b bs → eval (Bprod (b ∷ bs)) a ≡ (a Z.- b) Z.* eval (Bprod bs) a
  step a b bs = trans (eval-* (minus b) (Bprod bs) a)
    (cong (Z._* eval (Bprod bs) a) (eval-minus b a))

denominator-bound : ∀ m a bs → ∣ a ∣ ≤ m → All (λ b → ∣ b ∣ ≤ m) bs →
  ∣ eval (Bprod bs) a ∣ ≤ (m + m) ^ length bs
denominator-bound m a [] ha [] = ≤-reflexive (cong ∣_∣ (eval-const 1ℤ a))
denominator-bound m a (b ∷ bs) ha (h ∷ hs) =
  ≤-trans (≤-reflexive (cong ∣_∣ (step a b bs)))
    (mul (a Z.- b) (eval (Bprod bs) a) (≤-trans (IP.∣i-j∣≤∣i∣+∣j∣ a b) (+-mono-≤ ha h))
      (denominator-bound m a bs ha hs))

open import Data.Sum.Base using (inj₁; inj₂)

denominator-nonzero : ∀ a bs → All (a ≢_) bs → eval (Bprod bs) a ≢ 0ℤ
denominator-nonzero a [] [] e = one≢zero (trans (sym (eval-const 1ℤ a)) e)
  where
  one≢zero : 1ℤ ≢ 0ℤ
  one≢zero ()
denominator-nonzero a (b ∷ bs) (h ∷ hs) e
  with IP.i*j≡0⇒i≡0∨j≡0 (a Z.- b) {eval (Bprod bs) a} (trans (sym (step a b bs)) e)
... | inj₁ ab = h (IP.i-j≡0⇒i≡j a b ab)
... | inj₂ z = denominator-nonzero a bs hs z
