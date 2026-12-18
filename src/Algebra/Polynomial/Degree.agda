{-# OPTIONS --safe --without-K #-}
-- Degrees of polynomials with coefficient-level equality.
--
-- `Degree p d`: the coefficient of X^d is nonzero and every higher
-- coefficient is zero. With decidable equality of coefficients, `view`
-- decides whether p is the zero polynomial or finds its degree.
-- Degrees are unique (`degree-unique`) and invariant under ≈ₚ
-- (`degree-cong`).
--
-- Over an integral domain (`Domain`): deg(pq) = deg p + deg q
-- (`degree-*`), so A[X] has no zero divisors (`zero-product`) and a
-- nonzero polynomial can be cancelled (`cancel`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §1 (degree of a product over an integral domain).
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `Polynomial.natDegree_mul` and `Polynomial.leadingCoeff_mul`
--   (Mathlib/Algebra/Polynomial/Degree/*.lean, `NoZeroDivisors` case).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.Degree {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityˡ; +-identityʳ; zeroˡ; zeroʳ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

Zero : Poly → Set
Zero p = p ≈ₚ []

record Degree (p : Poly) (d : ℕ) : Set where
  constructor degree-at
  field
    leading : coeff p d ≢ 0#
    above : ∀ n → d < n → coeff p n ≡ 0#
open Degree public

-- The leading coefficient.
lc : ∀ {p d} → Degree p d → A
lc {p} {d} _ = coeff p d

degree-cong : ∀ {p q d} → p ≈ₚ q → Degree p d → Degree q d
degree-cong {d = d} e D = degree-at (λ z → leading D (trans (at e d) z)) (λ n lt → trans (sym (at e n)) (above D n lt))

degree-nonzero : ∀ {p d} → Degree p d → ¬ Zero p
degree-nonzero {d = d} D z = leading D (at z d)

degree-unique : ∀ {p d e} → Degree p d → Degree p e → d ≡ e
degree-unique {d = d} {e} D E with ℕP.<-cmp d e
... | tri< lt _ _ = ⊥-elim (leading E (above D e lt))
... | tri≈ _ eq _ = eq
... | tri> _ _ gt = ⊥-elim (leading D (above E d gt))

-- Degrees of a ∷ p.
shift : ∀ {a p d} → Degree p d → Degree (a ∷ p) (suc d)
shift D = degree-at (leading D) λ { (suc n) (s≤s lt) → above D n lt }

unshift : ∀ {a p d} → Degree (a ∷ p) (suc d) → Degree p d
unshift D = degree-at (leading D) λ n lt → above D (suc n) (s≤s lt)

constant-degree : ∀ {a p} → Degree (a ∷ p) 0 → Zero p
constant-degree D = coeffs λ n → above D (suc n) (s≤s z≤n)

------------------------------------------------------------------------
-- Deciding zero or degree.

data View (p : Poly) : Set where
  zero-poly : Zero p → View p
  degree : ∀ d → Degree p d → d < length p → View p

view : ∀ p → View p
view [] = zero-poly ≈-refl
view (a ∷ p) with view p
... | degree d D lt = degree (suc d) (shift D) (s≤s lt)
... | zero-poly z with a ≟ 0#
...   | yes a≡0 = zero-poly (coeffs λ { zero → a≡0 ; (suc n) → at z n })
...   | no a≢0 = degree 0 (degree-at a≢0 λ { (suc n) _ → at z n }) (s≤s z≤n)

------------------------------------------------------------------------
-- Integral domains.

module Domain (integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#) where

  degree-· : ∀ {a q e} → a ≢ 0# → Degree q e → Degree (a · q) e
  degree-· {a} {q} {e} a≢0 E = degree-at
    (λ z → integral a≢0 (leading E) (trans (sym (coeff-· a q e)) z))
    (λ n lt → trans (coeff-· a q n) (trans (cong (a *_) (above E n lt)) (zeroʳ a)))

  degree-* : ∀ {p q d e} → Degree p d → Degree q e → Degree (p *ₚ q) (d ℕ.+ e)
  degree-* {[]} D E = ⊥-elim (leading D refl)
  degree-* {a ∷ p} {q} {zero} {e} D E = degree-cong (≈-sym equal) (degree-· (leading D) E)
    where
    zs : ∀ n → coeff (0# ∷ p *ₚ q) n ≡ 0#
    zs zero = refl
    zs (suc n) = at (zero-* {p} q (constant-degree D)) n
    equal : (a ∷ p) *ₚ q ≈ₚ a · q
    equal = coeffs λ n → trans (coeff-*-cons a p q n)
      (trans (cong (λ v → a * coeff q n + v) (zs n)) (trans (+-identityʳ _) (sym (coeff-· a q n))))
  degree-* {a ∷ p} {q} {suc d} {e} D E = degree-at lead high
    where
    IH : Degree (p *ₚ q) (d ℕ.+ e)
    IH = degree-* (unshift D) E
    small : ∀ m → d ℕ.+ e ≤ m → coeff q (suc m) ≡ 0#
    small m le = above E (suc m) (s≤s (ℕP.≤-trans (ℕP.m≤n+m e d) le))
    lead : coeff ((a ∷ p) *ₚ q) (suc (d ℕ.+ e)) ≢ 0#
    lead z = leading IH (trans (sym (trans (cong (λ v → a * v + coeff (p *ₚ q) (d ℕ.+ e)) (small (d ℕ.+ e) ℕP.≤-refl))
      (trans (cong (λ v → v + coeff (p *ₚ q) (d ℕ.+ e)) (zeroʳ a)) (+-identityˡ _)))) (trans (sym (coeff-*-cons a p q (suc (d ℕ.+ e)))) z))
    high : ∀ n → suc (d ℕ.+ e) < n → coeff ((a ∷ p) *ₚ q) n ≡ 0#
    high (suc m) (s≤s lt) = trans (coeff-*-cons a p q (suc m))
      (trans (cong₂ (λ u v → a * u + v) (small m (ℕP.<⇒≤ lt)) (above IH m lt))
      (trans (cong (λ v → v + 0#) (zeroʳ a)) (+-identityʳ 0#)))

  zero-product : ∀ p q → Zero (p *ₚ q) → Zero p ⊎ Zero q
  zero-product p q z with view p | view q
  ... | zero-poly zp | _ = inj₁ zp
  ... | degree _ _ _ | zero-poly zq = inj₂ zq
  ... | degree d D _ | degree e E _ = ⊥-elim (degree-nonzero (degree-* D E) z)

  -- A nonzero factor can be cancelled.
  cancel : ∀ p {u v} → ¬ Zero p → p *ₚ u ≈ₚ p *ₚ v → u ≈ₚ v
  cancel p {u} {v} nz e with zero-product p (u +ₚ (-ₚ v))
    (≈-trans (*-sub p u v) (≈-trans (+-cong e ≈-refl) (sub-self (p *ₚ v))))
  ... | inj₁ zp = ⊥-elim (nz zp)
  ... | inj₂ zd = sub-zero u v zd

------------------------------------------------------------------------
-- Deciding equality of polynomials.

infix 4 _≈?_
_≈?_ : ∀ p q → Dec (p ≈ₚ q)
p ≈? q with view (p +ₚ (-ₚ q))
... | zero-poly z = yes (sub-zero p q z)
... | degree d D _ = no λ e → degree-nonzero D (≈-trans (+-cong e ≈-refl) (sub-self q))
