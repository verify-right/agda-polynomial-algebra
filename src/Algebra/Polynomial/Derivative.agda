{-# OPTIONS --safe --without-K #-}
-- The formal derivative of a polynomial.
--
-- (a + X·p)′ = p + X·p′. The coefficient of Xⁿ in p′ is (n + 1)·p_{n+1} (`coeff-deriv`), so the derivative respects
-- `_≈ₚ_`, is linear, and lowers the degree: deg p ≤ d gives deg p′ < d (`deriv-below`). Proved for every commutative
-- ring: the product rule (p q)′ = p′ q + p q′ (`deriv-*`) and (pⁿ⁺¹)′ = (n + 1)·pⁿ p′ (`deriv-power`).
-- `Algebra.Polynomial.Leibniz` has the product rule for the values of all Hasse derivatives at a point; here it is an
-- identity of polynomials for the first derivative.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b) `Polynomial.derivative_mul`,
--   `Polynomial.coeff_derivative` (Mathlib/Algebra/Polynomial/Derivative.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.Derivative {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Congruence isRing using (power)
open import Algebra.Polynomial.DegreeBound isRing using (Below; below; vanish)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (semiring; +-identityʳ)
open import Algebra.Properties.Semiring.Mult semiring using (×-comm-*)
  renaming (_×_ to infixr 8 _×ᴺ_)
open import Algebra.Properties.CommutativeMonoid.Mult (CommutativeRing.+-commutativeMonoid Ring) using (×-distrib-+)
import Polynomial.IntegerSolver polyRing as P
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

-- Binds more tightly than the negation -ₚ_, which has the default precedence 20.
infix 21 _′
_′ : Poly → Poly
[] ′ = []
(a ∷ p) ′ = p +ₚ (0# ∷ p ′)

private
  ×-zero : ∀ n → n ×ᴺ 0# ≡ 0#
  ×-zero zero = refl
  ×-zero (suc n) = trans (cong (0# +_) (×-zero n)) (+-identityʳ 0#)

coeff-deriv : ∀ p n → coeff (p ′) n ≡ suc n ×ᴺ coeff p (suc n)
coeff-deriv [] n = sym (×-zero (suc n))
coeff-deriv (a ∷ p) zero = coeff-+ p (0# ∷ p ′) zero
coeff-deriv (a ∷ p) (suc n) = trans (coeff-+ p (0# ∷ p ′) (suc n)) (cong (coeff p (suc n) +_) (coeff-deriv p n))

------------------------------------------------------------------------
-- Linearity and degree.

deriv-cong : ∀ {p q} → p ≈ₚ q → p ′ ≈ₚ q ′
deriv-cong {p} {q} e = coeffs λ n → trans (coeff-deriv p n)
  (trans (cong (suc n ×ᴺ_) (at e (suc n))) (sym (coeff-deriv q n)))

deriv-+ : ∀ p q → (p +ₚ q) ′ ≈ₚ p ′ +ₚ q ′
deriv-+ p q = coeffs λ n → trans (coeff-deriv (p +ₚ q) n)
  (trans (cong (suc n ×ᴺ_) (coeff-+ p q (suc n)))
  (trans (×-distrib-+ (coeff p (suc n)) (coeff q (suc n)) (suc n))
  (sym (trans (coeff-+ (p ′) (q ′) n) (cong₂ _+_ (coeff-deriv p n) (coeff-deriv q n))))))

deriv-· : ∀ a p → (a · p) ′ ≈ₚ a · p ′
deriv-· a p = coeffs λ n → trans (coeff-deriv (a · p) n)
  (trans (cong (suc n ×ᴺ_) (coeff-· a p (suc n)))
  (trans (sym (×-comm-* (suc n) a (coeff p (suc n))))
  (sym (trans (coeff-· a (p ′) n) (cong (a *_) (coeff-deriv p n))))))

deriv-neg : ∀ p → (-ₚ p) ′ ≈ₚ -ₚ p ′
deriv-neg p = ≈-trans (deriv-cong (neg-· p)) (≈-trans (deriv-· (- 1#) p) (≈-sym (neg-· (p ′))))

-- deg p ≤ d gives deg p′ < d.
deriv-below : ∀ {p d} → Below p (suc d) → Below (p ′) d
deriv-below {p} B = below λ n le → trans (coeff-deriv p n)
  (trans (cong (suc n ×ᴺ_) (vanish B (suc n) (s≤s le))) (×-zero (suc n)))

------------------------------------------------------------------------
-- Products and powers.

private
  -- X·(u + v) = X·u + X·v.
  shift-+ : ∀ u v → (0# ∷ (u +ₚ v)) ≈ₚ (0# ∷ u) +ₚ (0# ∷ v)
  shift-+ u v = cons-cong (sym (+-identityʳ 0#)) ≈-refl

deriv-* : ∀ p q → (p *ₚ q) ′ ≈ₚ p ′ *ₚ q +ₚ p *ₚ q ′
deriv-* [] q = ≈-refl
deriv-* (a ∷ p) q = begin
  (a · q +ₚ (0# ∷ p *ₚ q)) ′
    ≈⟨ deriv-+ (a · q) (0# ∷ p *ₚ q) ⟩
  (a · q) ′ +ₚ (p *ₚ q +ₚ (0# ∷ (p *ₚ q) ′))
    ≈⟨ +-cong (deriv-· a q) (+-cong (≈-refl {p *ₚ q})
         (≈-trans (cons-cong refl (deriv-* p q)) (shift-+ (p ′ *ₚ q) (p *ₚ q ′)))) ⟩
  a · q ′ +ₚ (p *ₚ q +ₚ ((0# ∷ p ′ *ₚ q) +ₚ (0# ∷ p *ₚ q ′)))
    ≈⟨ P.solve 4 (λ x y u v → x P.:+ (y P.:+ (u P.:+ v)) P.:= (y P.:+ u) P.:+ (x P.:+ v)) ≈-refl
         (a · q ′) (p *ₚ q) (0# ∷ p ′ *ₚ q) (0# ∷ p *ₚ q ′) ⟩
  (p *ₚ q +ₚ (0# ∷ p ′ *ₚ q)) +ₚ (a · q ′ +ₚ (0# ∷ p *ₚ q ′))
    ≈⟨ +-cong (≈-sym (≈-trans (*-distribʳ p (0# ∷ p ′) q) (+-cong (≈-refl {p *ₚ q}) (shift-* (p ′) q)))) (≈-refl {a · q ′ +ₚ (0# ∷ p *ₚ q ′)}) ⟩
  (a ∷ p) ′ *ₚ q +ₚ (a ∷ p) *ₚ q ′ ∎

private
  ·-+ˡ : ∀ a b p → (a + b) · p ≈ₚ a · p +ₚ b · p
  ·-+ˡ a b p = ≈-trans (≈-sym (*-const p (a + b)))
    (≈-trans (*-distribˡ p (const a) (const b)) (+-cong (*-const p a) (*-const p b)))

  1·-+ : ∀ k p → (1# + k) · p ≈ₚ p +ₚ k · p
  1·-+ k p = ≈-trans (·-+ˡ 1# k p) (+-cong (≈-trans (≈-sym (*-const p 1#)) (*-identityʳ p)) ≈-refl)

deriv-power : ∀ p n → power p (suc n) ′ ≈ₚ (suc n ×ᴺ 1#) · (power p n *ₚ p ′)
deriv-power p zero = ≈-trans (deriv-cong (*-identityʳ p)) (≈-sym (begin
  (1# + 0#) · (const 1# *ₚ p ′)   ≈⟨ ·-cong (+-identityʳ 1#) (*-identityˡ (p ′)) ⟩
  1# · p ′                        ≈⟨ ≈-sym (*-const (p ′) 1#) ⟩
  p ′ *ₚ const 1#                 ≈⟨ *-identityʳ (p ′) ⟩
  p ′                             ∎))
deriv-power p (suc n) = begin
  (p *ₚ q) ′                      ≈⟨ deriv-* p q ⟩
  p ′ *ₚ q +ₚ p *ₚ q ′            ≈⟨ +-cong (*-comm (p ′) q) (≈-trans (*-congʳ p (deriv-power p n))
                                       (≈-trans (*-· p k (power p n *ₚ p ′)) (·-cong refl (≈-sym (*-assoc p (power p n) (p ′)))))) ⟩
  q *ₚ p ′ +ₚ k · (q *ₚ p ′)      ≈⟨ ≈-sym (1·-+ k (q *ₚ p ′)) ⟩
  (1# + k) · (q *ₚ p ′)           ∎
  where
  q = power p (suc n)
  k = suc n ×ᴺ 1#
