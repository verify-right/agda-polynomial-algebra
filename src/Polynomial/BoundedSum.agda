{-# OPTIONS --safe --without-K #-}
-- Finite sums Σ_{d<n} f d over a commutative ring, with the index running over ℕ below a bound.
--   sumN (n+1) f = sumN n f + f n  (terms are added at the top).
-- Laws: congruence, additivity, scalar multiplication, vanishing, interchange of two sums (Fubini), and
-- collapsing a sum with one non-zero term. Laws of addition only are instances of `Algebra.BoundedSum`.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.BoundedSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _+_; _*_; 0#; _≈_; refl; sym; trans; +-identityˡ; +-identityʳ; zeroʳ; distribˡ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as ≡
import Polynomial.IntegerSolver R as S
open import Algebra.BoundedSum using (IsSum; hom; module CommutativeLaws)
open import Polynomial.Elimination (CommutativeRing.+-monoid R) using (homomorphism)

sumN : ℕ → (ℕ → Carrier) → Carrier
sumN zero f = 0#
sumN (suc n) f = sumN n f + f n

sumN-rules : IsSum (CommutativeRing.+-monoid R) sumN
sumN-rules = record { at-zero = λ f → refl ; at-suc = λ n f → refl }

private
  open CommutativeRing R using (+-monoid; +-commutativeMonoid)
  module Sum = CommutativeLaws +-commutativeMonoid sumN-rules

sumN-cong : ∀ n {f g : ℕ → Carrier} → (∀ d → d < n → f d ≈ g d) → sumN n f ≈ sumN n g
sumN-cong = Sum.cong

sumN-zero : ∀ n (f : ℕ → Carrier) → (∀ d → d < n → f d ≈ 0#) → sumN n f ≈ 0#
sumN-zero n f = Sum.vanishes n

sumN-+ : ∀ n (f g : ℕ → Carrier) → sumN n (λ d → f d + g d) ≈ sumN n f + sumN n g
sumN-+ = Sum.∙-homo

sumN-scale : ∀ n x (f : ℕ → Carrier) → x * sumN n f ≈ sumN n (λ d → x * f d)
sumN-scale n x f = hom +-monoid +-monoid sumN-rules sumN-rules
  (homomorphism (*ᴿ-cong refl) (distribˡ x) (zeroʳ x)) n f

-- Interchange of the order of summation.
sumN-swap : ∀ n m (f : ℕ → ℕ → Carrier) → sumN n (λ i → sumN m (λ j → f i j)) ≈ sumN m (λ j → sumN n (λ i → f i j))
sumN-swap = Sum.swap

-- A sum with one non-zero term.
sumN-single : ∀ n (f : ℕ → Carrier) q → q < n → (∀ d → d < n → d ≡.≢ q → f d ≈ 0#) → sumN n f ≈ f q
sumN-single = Sum.single

sumN-scaleʳ : ∀ n x (f : ℕ → Carrier) → sumN n f * x ≈ sumN n (λ d → f d * x)
sumN-scaleʳ n x f = trans (CommutativeRing.*-comm R _ x) (trans (sumN-scale n x f) (sumN-cong n (λ d _ → CommutativeRing.*-comm R x (f d))))

-- Change of basis in one variable:  Σ_e (Σ_d C e d · φ d) · g e  =  Σ_d φ d · Σ_e C e d · g e.
push : ∀ n (C : ℕ → ℕ → Carrier) (φ g : ℕ → Carrier) →
  sumN n (λ e → sumN n (λ d → C e d * φ d) * g e) ≈ sumN n (λ d → φ d * sumN n (λ e → C e d * g e))
push n C φ g = trans
  (sumN-cong n (λ e _ → sumN-scaleʳ n (g e) (λ d → C e d * φ d)))
  (trans (sumN-swap n n (λ e d → (C e d * φ d) * g e))
    (sumN-cong n (λ d _ → trans (sumN-cong n (λ e _ → S.solve 3 (λ x y z → (x S.:* y) S.:* z S.:= y S.:* (x S.:* z)) refl (C e d) (φ d) (g e)))
      (sym (sumN-scale n (φ d) (λ e → C e d * g e))))))

-- Both variables at once: with W d₁ d₂ = Σ_e C e₁ d₁ · C e₂ d₂ · v e₁ e₂,
--   Σ_e (Σ_d C e₁ d₁ φ₁ d₁)(Σ_d C e₂ d₂ φ₂ d₂) v e  =  Σ_d₁ Σ_d₂ φ₁ d₁ · φ₂ d₂ · W d₁ d₂.
bipush : ∀ n (C : ℕ → ℕ → Carrier) (φ₁ φ₂ : ℕ → Carrier) (v : ℕ → ℕ → Carrier) →
  sumN n (λ e₁ → sumN n (λ e₂ → (sumN n (λ d → C e₁ d * φ₁ d) * sumN n (λ d → C e₂ d * φ₂ d)) * v e₁ e₂))
  ≈ sumN n (λ d₁ → sumN n (λ d₂ → (φ₁ d₁ * φ₂ d₂) * sumN n (λ e₁ → sumN n (λ e₂ → (C e₁ d₁ * C e₂ d₂) * v e₁ e₂))))
bipush n C φ₁ φ₂ v =
  trans (sumN-cong n (λ e₁ _ → inner e₁))
  (trans (push n C φ₁ (λ e₁ → sumN n (λ d₂ → φ₂ d₂ * U e₁ d₂)))
    (sumN-cong n (λ d₁ _ → trans (*ᴿ-cong refl (trans (sumN-cong n (λ e₁ _ → trans (sumN-scale n (C e₁ d₁) (λ d₂ → φ₂ d₂ * U e₁ d₂))
                (sumN-cong n (λ d₂ _ → S.solve 3 (λ x y z → x S.:* (y S.:* z) S.:= y S.:* (x S.:* z)) refl (C e₁ d₁) (φ₂ d₂) (U e₁ d₂)))))
            (sumN-swap n n (λ e₁ d₂ → φ₂ d₂ * (C e₁ d₁ * U e₁ d₂)))))
        (trans (*ᴿ-cong refl (sumN-cong n (λ d₂ _ → sym (sumN-scale n (φ₂ d₂) (λ e₁ → C e₁ d₁ * U e₁ d₂)))))
          (trans (sumN-scale n (φ₁ d₁) _)
            (sumN-cong n (λ d₂ _ → trans (*ᴿ-cong refl (sumN-cong′ d₁ d₂)) (sym (CommutativeRing.*-assoc R (φ₁ d₁) (φ₂ d₂) _)))))))))
  where
  U : ℕ → ℕ → Carrier
  U e₁ d₂ = sumN n (λ e₂ → C e₂ d₂ * v e₁ e₂)
  inner : ∀ e₁ → sumN n (λ e₂ → (sumN n (λ d → C e₁ d * φ₁ d) * sumN n (λ d → C e₂ d * φ₂ d)) * v e₁ e₂)
                 ≈ sumN n (λ d → C e₁ d * φ₁ d) * sumN n (λ d₂ → φ₂ d₂ * U e₁ d₂)
  inner e₁ = trans (sumN-cong n (λ e₂ _ → CommutativeRing.*-assoc R _ _ _))
    (trans (sym (sumN-scale n (sumN n (λ d → C e₁ d * φ₁ d)) (λ e₂ → sumN n (λ d → C e₂ d * φ₂ d) * v e₁ e₂)))
      (*ᴿ-cong refl (push n C φ₂ (v e₁))))
  sumN-cong′ : ∀ d₁ d₂ → φ₂ d₂ * sumN n (λ e₁ → C e₁ d₁ * U e₁ d₂) ≈ φ₂ d₂ * sumN n (λ e₁ → sumN n (λ e₂ → (C e₁ d₁ * C e₂ d₂) * v e₁ e₂))
  sumN-cong′ d₁ d₂ = *ᴿ-cong refl (sumN-cong n (λ e₁ _ → trans (sumN-scale n (C e₁ d₁) _) (sumN-cong n (λ e₂ _ → sym (CommutativeRing.*-assoc R _ _ _)))))

-- Peeling the first term.
sumN-head : ∀ n (f : ℕ → Carrier) → sumN (suc n) f ≈ f 0 + sumN n (λ i → f (suc i))
sumN-head = Sum.head

-- Extending a bounded sum by vanishing terms.
sumN-ext : ∀ n m (f : ℕ → Carrier) → n ≤ m → (∀ e → n ≤ e → e < m → f e ≈ 0#) → sumN m f ≈ sumN n f
sumN-ext = Sum.extend
