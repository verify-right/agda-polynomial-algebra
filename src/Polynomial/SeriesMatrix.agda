{-# OPTIONS --safe --without-K #-}
-- The matrix of multiplication by a series, and its product law.
--
-- For a coefficient list a, `tm a i j = coeff a (i − j)` if j ≤ i and 0 otherwise: the lower-triangular Toeplitz matrix
-- of multiplication by a on K[X]/(Xⁿ) in the basis 1, X, …, Xⁿ⁻¹. The product law
--     Σ_{k<n} tm a i k · tm b k j  ≈  tm (a·b) i j        (i < n)
-- says that a ↦ tm a is multiplicative; with `Polynomial.FinSum` it is the law for the matrix product `_·_` of
-- `Matrix.Base`. The proof reduces the sum to the indices j ≤ k ≤ i and applies the Cauchy product formula
-- `Polynomial.CauchyProduct.coeff-*` after the shift k = j + x.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.SeriesMatrix {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; refl; sym; trans; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; *-comm)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _<_; _≤_)
import Data.Nat.Properties as NP
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Nullary.Negation using (contradiction)
import Relation.Binary.PropositionalEquality as PE
open import Polynomial.ListRing R using (Poly; coeff; _*ₚ_; at)
import Polynomial.ListRing R as B
open import Polynomial.BoundedSum R using (sumN; sumN-cong; sumN-zero; sumN-ext)
open import Polynomial.CauchyProduct R using (coeff-*)

tm : Poly → ℕ → ℕ → Carrier
tm a i k with k NP.≤? i
... | yes _ = coeff a (i ∸ k)
... | no _ = 0#

-- A bounded sum depends only on the value of its bound.
cast : ∀ {n n′} (f : ℕ → Carrier) → n PE.≡ n′ → sumN n f ≈ sumN n′ f
cast f PE.refl = refl

-- Splitting a bounded sum at j.
sumN-shift : ∀ j m (f : ℕ → Carrier) → sumN (j ℕ.+ m) f ≈ sumN j f + sumN m (λ x → f (j ℕ.+ x))
sumN-shift j zero f = trans (cast f (NP.+-identityʳ j)) (sym (+-identityʳ (sumN j f)))
sumN-shift j (suc m) f =
  trans (cast f (NP.+-suc j m))
  (trans (+ᴿ-cong (sumN-shift j m f) refl)
         (CommutativeRing.+-assoc R (sumN j f) (sumN m (λ x → f (j ℕ.+ x))) (f (j ℕ.+ m))))

tm-out : ∀ a i k → ¬ (k ≤ i) → tm a i k ≈ 0#
tm-out a i k nk with k NP.≤? i
... | yes le = contradiction le nk
... | no _ = refl

tm-in : ∀ a i k → k ≤ i → tm a i k ≈ coeff a (i ∸ k)
tm-in a i k le with k NP.≤? i
... | yes _ = refl
... | no nle = contradiction le nle

coeff-idx : ∀ p {m m′} → m PE.≡ m′ → coeff p m ≈ coeff p m′
coeff-idx p PE.refl = refl

-- Σ_{k<n} tm a i k · tm b k j ≈ tm (a·b) i j, for i < n.
product-no : ∀ n a b i j → ¬ (j ≤ i) → sumN n (λ k → tm a i k * tm b k j) ≈ tm (a *ₚ b) i j
product-no n a b i j nji = trans (sumN-zero n _ (λ k _ → term0 k)) (sym (tm-out (a *ₚ b) i j nji))
  where
  term0 : ∀ k → tm a i k * tm b k j ≈ 0#
  term0 k = by-ki (k NP.≤? i)
    where
    by-jk : k ≤ i → Dec (j ≤ k) → tm a i k * tm b k j ≈ 0#
    by-jk ki (yes jk) = contradiction (NP.≤-trans jk ki) nji
    by-jk ki (no njk) = trans (*ᴿ-cong refl (tm-out b k j njk)) (zeroʳ _)
    by-ki : Dec (k ≤ i) → tm a i k * tm b k j ≈ 0#
    by-ki (yes ki) = by-jk ki (j NP.≤? k)
    by-ki (no nki) = trans (*ᴿ-cong (tm-out a i k nki) refl) (zeroˡ _)

product-yes : ∀ n a b i j → i < n → j ≤ i → sumN n (λ k → tm a i k * tm b k j) ≈ tm (a *ₚ b) i j
product-yes n a b i j lt ji = trans step1 (trans step2 (trans step3 (trans step4 (trans (sym (coeff-* b a d)) step5))))
  where
  d = i ∸ j
  F : ℕ → Carrier
  F k = tm a i k * tm b k j
  step1 : sumN n F ≈ sumN (suc i) F
  step1 = sumN-ext (suc i) n F lt (λ e ie _ → trans (*ᴿ-cong (tm-out a i e (λ ei → NP.<-irrefl PE.refl (NP.<-≤-trans ie ei))) refl) (zeroˡ _))
  eq : suc i PE.≡ j ℕ.+ suc d
  eq = PE.sym (PE.trans (NP.+-suc j d) (PE.cong suc (NP.m+[n∸m]≡n ji)))
  step2 : sumN (suc i) F ≈ sumN j F + sumN (suc d) (λ x → F (j ℕ.+ x))
  step2 = trans (cast F eq) (sumN-shift j (suc d) F)
  low0 : sumN j F ≈ 0#
  low0 = sumN-zero j F (λ k kj → trans (*ᴿ-cong refl (tm-out b k j (λ jk → NP.<-irrefl PE.refl (NP.<-≤-trans kj jk)))) (zeroʳ _))
  step3 : sumN j F + sumN (suc d) (λ x → F (j ℕ.+ x)) ≈ sumN (suc d) (λ x → F (j ℕ.+ x))
  step3 = trans (+ᴿ-cong low0 refl) (+-identityˡ _)
  G : ℕ → Carrier
  G x = coeff b x * coeff a (d ∸ x)
  step4 : sumN (suc d) (λ x → F (j ℕ.+ x)) ≈ sumN (suc d) G
  step4 = sumN-cong (suc d) term
    where
    term : ∀ x → x < suc d → F (j ℕ.+ x) ≈ G x
    term x xd = trans (*ᴿ-cong (tm-in a i (j ℕ.+ x) jx≤i) (tm-in b (j ℕ.+ x) j (NP.m≤m+n j x)))
                 (trans (*-comm _ _) (*ᴿ-cong (coeff-idx b (NP.m+n∸m≡n j x)) (coeff-idx a (PE.trans (PE.sym (NP.∸-+-assoc i j x)) PE.refl))))
      where jx≤i : j ℕ.+ x ≤ i
            jx≤i = PE.subst (j ℕ.+ x ≤_) (NP.m+[n∸m]≡n ji) (NP.+-monoʳ-≤ j (ℕ.s≤s⁻¹ xd))
  step5 : coeff (b *ₚ a) d ≈ tm (a *ₚ b) i j
  step5 = trans (at (B.*-comm b a) d) (sym (tm-in (a *ₚ b) i j ji))

product : ∀ n a b i j → i < n → sumN n (λ k → tm a i k * tm b k j) ≈ tm (a *ₚ b) i j
product n a b i j lt = go (j NP.≤? i)
  where
  go : Dec (j ≤ i) → sumN n (λ k → tm a i k * tm b k j) ≈ tm (a *ₚ b) i j
  go (yes ji) = product-yes n a b i j lt ji
  go (no nji) = product-no n a b i j nji

------------------------------------------------------------------------
-- a ↦ tm a is additive and sends 1 to the identity.

open import Polynomial.ListRing R using (_+ₚ_; const; coeff-+)
open CommutativeRing R using (1#)

tm-+ : ∀ a b i k → tm (a +ₚ b) i k ≈ tm a i k + tm b i k
tm-+ a b i k = go (k NP.≤? i)
  where
  go : Dec (k ≤ i) → tm (a +ₚ b) i k ≈ tm a i k + tm b i k
  go (yes ki) = trans (tm-in (a +ₚ b) i k ki) (trans (coeff-+ a b (i ∸ k)) (+ᴿ-cong (sym (tm-in a i k ki)) (sym (tm-in b i k ki))))
  go (no nki) = trans (tm-out (a +ₚ b) i k nki) (sym (trans (+ᴿ-cong (tm-out a i k nki) (tm-out b i k nki)) (+-identityˡ 0#)))

-- tm 1 is the identity matrix.
tm-one-diag : ∀ i → tm (const 1#) i i ≈ 1#
tm-one-diag i = trans (tm-in (const 1#) i i NP.≤-refl) (coeff-idx (const 1#) (NP.n∸n≡0 i))

tm-one-off : ∀ i k → ¬ (i PE.≡ k) → tm (const 1#) i k ≈ 0#
tm-one-off i k ne = go (k NP.≤? i)
  where
  go : Dec (k ≤ i) → tm (const 1#) i k ≈ 0#
  go (no nki) = tm-out (const 1#) i k nki
  go (yes ki) = trans (tm-in (const 1#) i k ki) (pos (i ∸ k) (λ e → ne (NP.≤-antisym (NP.m∸n≡0⇒m≤n e) ki)))
    where
    pos : ∀ m → ¬ (m PE.≡ 0) → coeff (const 1#) m ≈ 0#
    pos zero nz = contradiction PE.refl nz
    pos (suc m) _ = refl
