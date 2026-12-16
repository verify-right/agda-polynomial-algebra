{-# OPTIONS --safe --without-K #-}
-- Coefficients of a product: coeff (p *ₚ q) n = Σ_{i ≤ n} coeff p i · coeff q (n − i).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.CauchyProduct {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R
open import Polynomial.BoundedSum R using (sumN; sumN-cong; sumN-head; sumN-zero)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _<_; _≤_)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Nullary using (Dec; yes; no)
open import Data.List.Base using ([]; _∷_)
open CommutativeRing R using (Carrier; _+_; _*_; 0#; _≈_; refl; sym; trans; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)

coeff-* : ∀ p q n → coeff (p *ₚ q) n ≈ sumN (suc n) (λ i → coeff p i * coeff q (n ∸ i))
coeff-* [] q n = sym (sumN-zero (suc n) _ (λ i _ → zeroˡ _))
coeff-* (a ∷ p) q n = trans (coeff-*-cons a p q n) (trans (+ᴿ-cong refl tail) (sym (sumN-head n _)))
  where
  tail : coeff (0# ∷ p *ₚ q) n ≈ sumN n (λ i → coeff p i * coeff q (n ∸ suc i))
  tail = go n
    where
    go : ∀ n → coeff (0# ∷ p *ₚ q) n ≈ sumN n (λ i → coeff p i * coeff q (n ∸ suc i))
    go zero = refl
    go (suc m) = coeff-* p q m

-- Degrees add: Lt m p and Lt n q give coeff (p q) t = 0 once m + n ≤ t + 1 (deg p ≤ m−1, deg q ≤ n−1).
coeff-*-zero : ∀ {m n} p q → Lt m p → Lt n q → ∀ t → m ℕ.+ n ≤ suc t → coeff (p *ₚ q) t ≈ 0#
coeff-*-zero {m} {n} p q lp lq t le = trans (coeff-* p q t) (sumN-zero (suc t) _ term)
  where
  term : ∀ i → i < suc t → coeff p i * coeff q (t ∸ i) ≈ 0#
  term i _ = by (m NP.≤? i)
    where
    by : Dec (m ≤ i) → _
    by (yes m≤i) = trans (*ᴿ-cong (lp i m≤i) refl) (zeroˡ _)
    by (no ¬m≤i) = trans (*ᴿ-cong refl (lq (t ∸ i) (NP.m+n≤o⇒m≤o∸n n i≤ )) ) (zeroʳ _)
      where
      i<m = NP.≰⇒> ¬m≤i
      i≤ : n ℕ.+ i ≤ t
      i≤ = NP.≤-pred (NP.≤-trans (NP.≤-trans (NP.≤-reflexive (≡.sym (NP.+-suc n i))) (NP.+-monoʳ-≤ n i<m)) (NP.≤-trans (NP.≤-reflexive (NP.+-comm n m)) le))
