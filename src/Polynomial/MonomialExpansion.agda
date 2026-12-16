{-# OPTIONS --safe --without-K #-}
-- Monomials in a monic basis.  For monic b_d of degree d (d < D) and e < D, the monomial Xᵉ is Σ_{d<D} c d · b_d with
--   * c d = 0 for d > e   (Xᵉ has degree ≤ e),
--   * Σ_{d<D} c d · coeff b_d e′ = δ(e, e′)   (coefficient comparison).
-- These two facts are what a change from monomial to monic-basis coordinates uses (`Arithmetic.MultiplicityFootprint`).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MonomialExpansion {κ ℓ} (R : CommutativeRing κ ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (pow)
open import Polynomial.BoundedSum R using (sumN; sumN-cong)
open import Polynomial.MonicBasisExpansion R
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Polynomial.MixedRadixBasis R using (Monic)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Level
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Relation.Nullary using (Dec; yes; no)
open import Data.List.Base using ([]; _∷_)
open CommutativeRing R using (Carrier; _+_; _*_; 0#; 1#; _≈_; refl; sym; trans; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)

-- Kronecker delta.
kron : ℕ → ℕ → Carrier
kron zero zero = 1#
kron zero (suc _) = 0#
kron (suc _) zero = 0#
kron (suc a) (suc b) = kron a b

coeff-pow-X : ∀ e e′ → coeff (pow X e) e′ ≈ kron e e′
coeff-pow-X zero zero = refl
coeff-pow-X zero (suc e′) = refl
coeff-pow-X (suc e) e′ = trans (at (X-shift (pow X e)) e′) (go e′)
  where
  go : ∀ e′ → coeff (0# ∷ pow X e) e′ ≈ kron (suc e) e′
  go zero = refl
  go (suc e′) = coeff-pow-X e e′

kron-refl : ∀ e → kron e e ≈ 1#
kron-refl zero = refl
kron-refl (suc e) = kron-refl e

kron-neq : ∀ e e′ → e ≢ e′ → kron e e′ ≈ 0#
kron-neq zero zero ne = ⊥-elim (ne ≡.refl)
kron-neq zero (suc e′) _ = refl
kron-neq (suc e) zero _ = refl
kron-neq (suc e) (suc e′) ne = kron-neq e e′ (λ eq → ne (≡.cong suc eq))

kron-off : ∀ e e′ → e < e′ → kron e e′ ≈ 0#
kron-off zero (suc e′) _ = refl
kron-off (suc e) (suc e′) (ℕ.s≤s lt) = kron-off e e′ lt

-- coefficientwise form of a linear combination
coeff-lincomb : ∀ D (c : ℕ → Carrier) (b : ℕ → Poly) j →
  coeff (lincomb D c b) j ≈ sumN D (λ d → c d * coeff (b d) j)
coeff-lincomb zero c b j = refl
coeff-lincomb (suc D) c b j = trans (coeff-+ (lincomb D c b) (c D · b D) j) (+ᴿ-cong (coeff-lincomb D c b j) (coeff-· (c D) (b D) j))

module _ (b : ℕ → Poly) (D : ℕ) (mon : ∀ d → d < D → Monic d (b d)) where

  -- Xᵉ = Σ_{d<D} c d · b d, with c triangular and its coefficients matching δ(e, ·).
  Facts : ℕ → (ℕ → Carrier) → Set _
  Facts e c = pow X e ≈ₚ lincomb D c b × (∀ d → e < d → d < D → c d ≈ 0#) × (∀ e′ → sumN D (λ d → c d * coeff (b d) e′) ≈ kron e e′)

  monomial-expansion : ∀ e → e < D →
    Σ (ℕ → Carrier) λ c → Facts e c
  monomial-expansion e e<D with expand b D mon D NP.≤-refl (pow X e) lt
    where
    lt : Lt D (pow X e)
    lt i D≤i = trans (coeff-pow-X e i) (kron-off e i (NP.<-≤-trans e<D D≤i))
  ... | c , eq , supp = c , eq , (λ d e<d d<D → supp (suc e) (λ i se≤i → trans (coeff-pow-X e i) (kron-off e i se≤i)) d e<d d<D)
    , λ e′ → trans (sym (coeff-lincomb D c b e′)) (trans (sym (at eq e′)) (coeff-pow-X e e′))

  -- The coefficients as one total function of (e, d); the facts hold for e < D.
  private
    pick : ∀ e → Dec (e < D) → ℕ → Carrier
    pick e (yes lt) = proj₁ (monomial-expansion e lt)
    pick e (no _) = λ _ → 0#

    pick-facts : ∀ e (dc : Dec (e < D)) → e < D → Facts e (pick e dc)
    pick-facts e (yes lt) _ = proj₂ (monomial-expansion e lt)
    pick-facts e (no ¬lt) lt = ⊥-elim (¬lt lt)

  monomial-coefficients : ℕ → ℕ → Carrier
  monomial-coefficients e = pick e (e NP.<? D)

  monomial-coefficients-facts : ∀ e → e < D → Facts e (monomial-coefficients e)
  monomial-coefficients-facts e = pick-facts e (e NP.<? D)
