{-# OPTIONS --safe --without-K #-}
-- Power sums of a series from a convolution recurrence.
--
-- Let l₀ = 1 and let S : ℕ → R satisfy, for 1 ≤ n ≤ M,
--     n · lₙ = Σ_{r<n} S_{r+1} · l_{n−1−r}.
-- This says T·L′ = L·Σ_{r≥1} S_r Tʳ modulo T^{M+1} for L = Σ lₙ Tⁿ. Then the power sums of the polynomial
-- L truncated at degree M satisfy  powerSum L n = − S_n  for 1 ≤ n ≤ M.
-- Proof: both −Σ aₙ(L) Tⁿ (`Truncation.logD-poly`) and Σ S_r Tʳ are logarithmic derivatives of L, and
-- `Truncation.logD-unique` identifies them.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.LogDerivativeSeries {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _<_; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring R) using (sum)
open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid R) using (_×_)
open import Polynomial.ListRing R
open import Polynomial.ListTruncated R
open import Polynomial.CauchyProduct R using (coeff-*)
open import Polynomial.BoundedSum R using (sumN; sumN-cong; sumN-head)
open import Polynomial.FinSum R using (sum≈sumN)
open import Polynomial.PowerSumRecursion R using (powerSum; coeff-θ; θ)
open import Polynomial.LogDerivative R using (series; coeff-series; module Truncation)
open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; 1#; refl; sym; trans; setoid; zeroˡ; +-identityˡ; -_; -‿cong)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)
open import Algebra.Properties.Group (CommutativeRing.+-group R) using (⁻¹-involutive)

-- The series Σ_{r ≥ 1} S_r Tʳ.
shiftS : (ℕ → Carrier) → ℕ → Carrier
shiftS S zero = 0#
shiftS S (suc r) = S (suc r)

module _ (M : ℕ) (l S : ℕ → Carrier) where
  private
    N = suc M
    s = series N l
    a = series N (shiftS S)
  open Truncation N

  -- The convolution recurrence gives T·s′ = s·a modulo T^{M+1}.
  logD-series : (∀ m → m < M → suc m × l (suc m) ≈ sumN (suc m) (λ r → S (suc r) * l (m ∸ r))) →
    LogD s a
  logD-series rec = agree go
    where
    open import Relation.Binary.Reasoning.Setoid setoid
    open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid R) using (×-congʳ; ×-homo-0)

    go : ∀ n → n < N → coeff (θ s) n ≈ coeff (s *ₚ a) n
    go n n<N = trans (coeff-θ s n) (trans (×-congʳ n (coeff-series N l n n<N))
      (trans (conv n n<N) (sym (at (*-comm s a) n))))
      where
      conv : ∀ n → n < N → n × l n ≈ coeff (a *ₚ s) n
      conv zero _ = begin
        0 × l 0 ≈⟨ ×-homo-0 (l 0) ⟩
        0# ≈⟨ sym (+-identityˡ 0#) ⟩
        0# + 0# ≈⟨ +ᴿ-cong refl (sym (trans (*ᴿ-cong (coeff-series N (shiftS S) 0 (s≤s ℕ.z≤n)) refl) (zeroˡ _))) ⟩
        0# + coeff a 0 * coeff s 0 ≈⟨ sym (coeff-* a s 0) ⟩
        coeff (a *ₚ s) 0 ∎
      conv (suc m) sm<N = begin
        suc m × l (suc m) ≈⟨ rec m (NP.≤-pred sm<N) ⟩
        sumN (suc m) (λ r → S (suc r) * l (m ∸ r))
          ≈⟨ sym (+-identityˡ _) ⟩
        0# + sumN (suc m) (λ r → S (suc r) * l (m ∸ r))
          ≈⟨ +ᴿ-cong (sym (trans (*ᴿ-cong (coeff-series N (shiftS S) 0 (s≤s ℕ.z≤n)) refl) (zeroˡ _)))
               (sumN-cong (suc m) (λ r r<sm → sym (*ᴿ-cong
                 (coeff-series N (shiftS S) (suc r) (NP.≤-<-trans r<sm sm<N))
                 (coeff-series N l (m ∸ r) (NP.≤-<-trans (NP.m∸n≤m m r) (NP.<-trans (NP.n<1+n m) sm<N)))))) ⟩
        coeff a 0 * coeff s (suc m ∸ 0) + sumN (suc m) (λ r → coeff a (suc r) * coeff s (suc m ∸ suc r))
          ≈⟨ sym (sumN-head (suc m) (λ i → coeff a i * coeff s (suc m ∸ i))) ⟩
        sumN (suc (suc m)) (λ i → coeff a i * coeff s (suc m ∸ i))
          ≈⟨ sym (coeff-* a s (suc m)) ⟩
        coeff (a *ₚ s) (suc m) ∎

  -- Power sums of L = Σ_{n ≤ M} lₙ Tⁿ: powerSum L n = − S_n for 1 ≤ n ≤ M.
  powerSum-series : l 0 ≈ 1# →
    (∀ m → m < M → suc m × l (suc m) ≈ sumN (suc m) (λ r → S (suc r) * l (m ∸ r))) →
    ∀ m → m < M → powerSum s (suc m) ≈ - S (suc m)
  powerSum-series l0 rec m m<M = trans (sym (⁻¹-involutive _)) (-‿cong (sym from-unique))
    where
    sm<N : suc m < N
    sm<N = s≤s m<M
    from-unique : S (suc m) ≈ - powerSum s (suc m)
    from-unique = trans (sym (coeff-series N (shiftS S) (suc m) sm<N))
      (trans (low (logD-unique {s} {a} { -ₚ powerSums s} l0 (logD-series rec) (logD-poly s l0)) (suc m) sm<N)
        (trans (coeff-neg (powerSums s) (suc m)) (-‿cong (coeff-series N (powerSum s) (suc m) sm<N))))
