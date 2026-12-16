{-# OPTIONS --safe --without-K #-}
-- Solving a Hankel system with an anti-triangular unit pattern, over any commutative ring.
-- Data: μ : ℕ → R with μ n = 0 for n < m and μ m = 1, and y : ℕ → R; k + t = m + 1.
-- Claim: there is g : ℕ → R with  Σ_{j<t} g j · μ (e + j) = y e  for every k ≤ e < k + t.
-- Proof: determine g from the top, g_{t−1−p} at step p; the coefficient μ(e + t−1−p) is 1 for e = k + p and 0 for e < k + p,
-- so earlier equations are unchanged.  (Used for the dual of a multiplicity code: `Arithmetic.MultiplicityDuality`.)
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.AntiTriangularSolve {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _+_; _*_; -_; 0#; 1#; _≈_; refl; sym; trans; +-identityˡ; +-identityʳ; zeroʳ; zeroˡ; *-identityʳ; -‿inverseʳ; +-assoc; +-comm; distribʳ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)
open import Polynomial.BoundedSum R using (sumN; sumN-cong; sumN-+; sumN-single; sumN-zero; sumN-scale)
open import Polynomial.MonomialExpansion R using (kron; kron-refl; kron-neq)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡
import Polynomial.IntegerSolver R as RS
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Empty using (⊥-elim)

module _ (μ y : ℕ → Carrier) (k t m : ℕ) (kt : k ℕ.+ t ≡.≡ suc m)
  (μ0 : ∀ n → n < m → μ n ≈ 0#) (μ1 : μ m ≈ 1#) where

  Eq : (ℕ → Carrier) → ℕ → Set _
  Eq g e = sumN t (λ j → g j * μ (e ℕ.+ j)) ≈ y e

  -- Adding x at position q changes the sum by x · μ (e + q).
  bump : ∀ (g : ℕ → Carrier) (x : Carrier) (q e : ℕ) → q < t → sumN t (λ j → (g j + x * kron j q) * μ (e ℕ.+ j)) ≈ sumN t (λ j → g j * μ (e ℕ.+ j)) + x * μ (e ℕ.+ q)
  bump g x q e q<t = trans (sumN-cong t term)
    (trans (sumN-+ t (λ j → g j * μ (e ℕ.+ j)) (λ j → x * (kron j q * μ (e ℕ.+ j))))
      (+ᴿ-cong refl (trans (sym (sumN-scale t x (λ j → kron j q * μ (e ℕ.+ j)))) (*ᴿ-cong refl single))))
    where
    term : ∀ j → j < t → (g j + x * kron j q) * μ (e ℕ.+ j) ≈ g j * μ (e ℕ.+ j) + x * (kron j q * μ (e ℕ.+ j))
    term j _ = trans (distribʳ (μ (e ℕ.+ j)) (g j) (x * kron j q)) (+ᴿ-cong refl (CommutativeRing.*-assoc R x (kron j q) (μ (e ℕ.+ j))))
    off : ∀ j → j < t → j ≡.≢ q → kron j q * μ (e ℕ.+ j) ≈ 0#
    off j _ ne = trans (*ᴿ-cong (kron-neq j q ne) refl) (zeroˡ _)
    single : sumN t (λ j → kron j q * μ (e ℕ.+ j)) ≈ μ (e ℕ.+ q)
    single = trans (sumN-single t (λ j → kron j q * μ (e ℕ.+ j)) q q<t off) (trans (*ᴿ-cong (kron-refl q) refl) (CommutativeRing.*-identityˡ R _))

  q₀-lt : ∀ p → p < t → t ∸ suc p < t
  q₀-lt p p<t = go t p p<t
    where
    go : ∀ t p → p < t → t ∸ suc p < t
    go (suc t) p _ = ℕ.s≤s (NP.m∸n≤m t p)

  -- suc p + (t ∸ suc p) = t.
  split : ∀ p → p < t → suc p ℕ.+ (t ∸ suc p) ≡.≡ t
  split p p<t = NP.m+[n∸m]≡n p<t

  idx-top : ∀ p → p < t → (k ℕ.+ p) ℕ.+ (t ∸ suc p) ≡.≡ m
  idx-top p p<t = NP.suc-injective (≡.trans (≡.cong suc (NP.+-assoc k p (t ∸ suc p)))
    (≡.trans (≡.sym (NP.+-suc k (p ℕ.+ (t ∸ suc p)))) (≡.trans (≡.cong (k ℕ.+_) (split p p<t)) kt)))

  idx-low : ∀ p q → p < t → q < p → (k ℕ.+ q) ℕ.+ (t ∸ suc p) < m
  idx-low p q p<t q<p = ℕ.s≤s⁻¹ (NP.≤-trans le (NP.≤-reflexive kt))
    where
    q₀ = t ∸ suc p
    eqL : suc (suc ((k ℕ.+ q) ℕ.+ q₀)) ≡.≡ k ℕ.+ (suc (suc q) ℕ.+ q₀)
    eqL = ≡.trans (≡.cong (λ z → suc (suc z)) (NP.+-assoc k q q₀)) (≡.trans (≡.cong suc (≡.sym (NP.+-suc k (q ℕ.+ q₀)))) (≡.sym (NP.+-suc k (suc (q ℕ.+ q₀)))))
    le : suc (suc ((k ℕ.+ q) ℕ.+ q₀)) ℕ.≤ k ℕ.+ t
    le = ≡.subst (ℕ._≤ k ℕ.+ t) (≡.sym eqL) (NP.+-monoʳ-≤ k (NP.≤-trans (NP.+-monoˡ-≤ q₀ (ℕ.s≤s q<p)) (NP.≤-reflexive (split p p<t))))

  step : ∀ p → p < t → Σ (ℕ → Carrier) (λ g → ∀ q → q < p → Eq g (k ℕ.+ q)) → Σ (ℕ → Carrier) (λ g → ∀ q → q < suc p → Eq g (k ℕ.+ q))
  step p p<t (g , eqs) = g′ , all
    where
    q₀ = t ∸ suc p
    S = sumN t (λ j → g j * μ ((k ℕ.+ p) ℕ.+ j))
    x = y (k ℕ.+ p) + (- S)
    g′ : ℕ → Carrier
    g′ j = g j + x * kron j q₀
    q₀<t = q₀-lt p p<t
    all : ∀ q → q < suc p → Eq g′ (k ℕ.+ q)
    all q q<sp = by (NP.<-cmp q p)
      where
      by : _ → Eq g′ (k ℕ.+ q)
      by (tri< q<p _ _) = trans (bump g x q₀ (k ℕ.+ q) q₀<t)
        (trans (+ᴿ-cong (eqs q q<p) (trans (*ᴿ-cong refl (μ0 _ (idx-low p q p<t q<p))) (zeroʳ x))) (+-identityʳ _))
      by (tri≈ _ ≡.refl _) = trans (bump g x q₀ (k ℕ.+ p) q₀<t)
        (trans (+ᴿ-cong refl (trans (*ᴿ-cong refl (trans (CommutativeRing.reflexive R (≡.cong μ (idx-top p p<t))) μ1)) (*-identityʳ x)))
          (RS.solve 2 (λ a b → a RS.:+ (b RS.:+ RS.:- a) RS.:= b) refl S (y (k ℕ.+ p))))
      by (tri> _ _ p<q) = ⊥-elim (NP.<⇒≱ q<sp p<q)

  build : ∀ p → p ≤ t → Σ (ℕ → Carrier) (λ g → ∀ q → q < p → Eq g (k ℕ.+ q))
  build zero _ = (λ _ → 0#) , λ q ()
  build (suc p) sp≤t = step p sp≤t (build p (NP.<⇒≤ sp≤t))

  -- Solution of Σ_{j<t} g j · μ (e + j) = y e for k ≤ e < k + t.
  solve : Σ (ℕ → Carrier) (λ g → ∀ e → k ≤ e → e < k ℕ.+ t → sumN t (λ j → g j * μ (e ℕ.+ j)) ≈ y e)
  solve with build t NP.≤-refl
  ... | g , eqs = g , λ e k≤e e<kt → ≡.subst (λ z → sumN t (λ j → g j * μ (z ℕ.+ j)) ≈ y z) (NP.m+[n∸m]≡n k≤e) (eqs (e ∸ k) (NP.+-cancelˡ-< k _ _ (≡.subst (_< k ℕ.+ t) (≡.sym (NP.m+[n∸m]≡n k≤e)) e<kt)))
