{-# OPTIONS --safe --without-K #-}
-- Summation over anti-diagonals: for c with c m = 0 for m ≥ r,
--   Σ_{n<r} c n · Σ_{i≤n} F i (n − i)  =  Σ_{i<r} Σ_{j<r} c (i + j) · F i j.
-- (`triangle`: the same with the triangular range j < r − i and arbitrary c; the square range follows by vanishing of c.)
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.AntiDiagonalSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _+_; _*_; 0#; _≈_; refl; sym; trans; +-identityʳ; zeroʳ; zeroˡ; setoid)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)
open import Polynomial.BoundedSum R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _∸_)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.Reasoning.Setoid setoid

module _ (c : ℕ → Carrier) (F : ℕ → ℕ → Carrier) where

  diagonal : ℕ → Carrier
  diagonal r = sumN r (λ n → c n * sumN (suc n) (λ i → F i (n ∸ i)))

  triangular : ℕ → Carrier
  triangular r = sumN r (λ i → sumN (r ∸ i) (λ j → c (i ℕ.+ j) * F i j))

  private
    ≡-≈ : ∀ {x y} → x ≡.≡ y → x ≈ y
    ≡-≈ ≡.refl = refl

    G : ℕ → ℕ → Carrier
    G i j = c (i ℕ.+ j) * F i j

    -- Row i of the triangle gains one term when r grows.
    row : ∀ r i → i ℕ.< r → sumN (suc r ∸ i) (G i) ≈ sumN (r ∸ i) (G i) + c r * F i (r ∸ i)
    row r i i<r = trans (≡-≈ (≡.cong (λ z → sumN z (G i)) (NP.+-∸-assoc 1 (NP.<⇒≤ i<r))))
      (+ᴿ-cong refl (*ᴿ-cong (≡-≈ (≡.cong c (NP.m+[n∸m]≡n (NP.<⇒≤ i<r)))) refl))

  triangle : ∀ r → diagonal r ≈ triangular r
  triangle zero = refl
  triangle (suc r) = begin
    diagonal r + c r * sumN (suc r) (λ i → F i (r ∸ i))
      ≈⟨ +ᴿ-cong (triangle r) (CommutativeRing.distribˡ R _ _ _) ⟩
    triangular r + (c r * sumN r (λ i → F i (r ∸ i)) + c r * F r (r ∸ r))
      ≈⟨ sym (CommutativeRing.+-assoc R _ _ _) ⟩
    (triangular r + c r * sumN r (λ i → F i (r ∸ i))) + c r * F r (r ∸ r)
      ≈⟨ +ᴿ-cong (+ᴿ-cong refl (sumN-scale r (c r) _)) (*ᴿ-cong refl (≡-≈ (≡.cong (F r) (NP.n∸n≡0 r)))) ⟩
    (triangular r + sumN r (λ i → c r * F i (r ∸ i))) + c r * F r 0
      ≈⟨ +ᴿ-cong (sym (sumN-+ r _ _)) (sym (trans (≡-≈ (≡.cong (λ z → sumN z (G r)) (NP.+-∸-assoc 1 {r} {r} NP.≤-refl))) (trans (≡-≈ (≡.cong (λ z → sumN (suc z) (G r)) (NP.n∸n≡0 r))) (trans (CommutativeRing.+-identityˡ R _) (*ᴿ-cong (≡-≈ (≡.cong c (NP.+-identityʳ r))) refl))))) ⟩
    sumN r (λ i → sumN (r ∸ i) (G i) + c r * F i (r ∸ i)) + sumN (suc r ∸ r) (G r)
      ≈⟨ +ᴿ-cong (sym (sumN-cong r (λ i i<r → row r i i<r))) refl ⟩
    sumN r (λ i → sumN (suc r ∸ i) (G i)) + sumN (suc r ∸ r) (G r) ∎

-- Square range, assuming c vanishes from r on.
anti-diagonal : ∀ r (c : ℕ → Carrier) (F : ℕ → ℕ → Carrier) → (∀ m → r ≤ m → c m ≈ 0#) →
  sumN r (λ n → c n * sumN (suc n) (λ i → F i (n ∸ i))) ≈ sumN r (λ i → sumN r (λ j → c (i ℕ.+ j) * F i j))
anti-diagonal r c F vz = trans (triangle c F r) (sumN-cong r (λ i i<r → sym (sumN-ext (r ∸ i) r _ (NP.m∸n≤m r i)
  (λ j rj j<r → trans (*ᴿ-cong (vz (i ℕ.+ j) (NP.≤-trans (NP.≤-reflexive (≡.sym (NP.m+[n∸m]≡n (NP.<⇒≤ i<r)))) (NP.+-monoʳ-≤ i rj))) refl) (zeroˡ _)))))
