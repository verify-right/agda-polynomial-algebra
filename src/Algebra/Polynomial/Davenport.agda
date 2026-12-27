{-# OPTIONS --safe --without-K #-}
-- Davenport's bound for the difference of a cube and a square of polynomials over a discrete field.
--
-- Let f and g be coprime, 3·1 ≠ 0 and f′ ≠ 0. Then f³ − g² ≠ 0 and deg f + 2 ≤ 2 deg(f³ − g²) (`davenport`), that is,
-- deg(f³ − g²) ≥ deg f / 2 + 1. In characteristic 0, f′ ≠ 0 holds for every nonconstant f (`davenport₀`).
--
-- Proof. Apply the abc bound to (f³ − g²) + g² = f³ with the common divisors 1, g, f² of each term and its derivative:
-- max < deg(f³ − g²) + deg g + deg f. Add the cases 3 deg f ≤ max and 2 deg g ≤ max.
-- Davenport proved the bound over the complex numbers without the coprimality assumption, for f³ ≠ g²; that case is
-- not covered here.
-- References: H. Davenport, "On f³(t) − g²(t)", Norske Vid. Selsk. Forh. (Trondheim) 38 (1965), 86–87; N. Snyder,
--   "An alternate proof of Mason's theorem", Elem. Math. 55 (2000), 93–94 (the abc bound).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.Davenport {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Polynomial.Base isField hiding (_+_)
open import Algebra.Polynomial.Congruence isField using (Coprime; coprime-sym; coprime-pow; power)
open import Algebra.Polynomial.CoprimeDivisors isField using (coprime-difference)
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
open import Algebra.Polynomial.Derivative isField
open import Algebra.Polynomial.DegreeBound isField using (below-zero; module Decidable)
open Decidable _≟_ using (degree-below)
open Decidable.Field _≟_ inverse using (degree-power)
open import Algebra.Polynomial.MasonStothers isField _≟_ inverse using (bound)
open import Algebra.Polynomial.VanishingDerivative isField _≟_ inverse
open import Algebra.Polynomial.Wronskian isField
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (semiring)
open import Algebra.Properties.Semiring.Mult semiring renaming (_×_ to infixr 8 _×ᴺ_) using ()
import Polynomial.IntegerSolver polyRing as P
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using ([])
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; subst; subst₂)

private
  -- d, y, x are the degrees of f³ − g², g, f.
  combine : ∀ d y x → suc (d ⊔ 2 ℕ.* y ⊔ 3 ℕ.* x) + (0 + 1 ℕ.* y + 2 ℕ.* x) ≤ d + 2 ℕ.* y + 3 ℕ.* x → x + 2 ≤ 2 ℕ.* d
  combine d y x h = ℕP.+-cancelʳ-≤ (2 ℕ.* x + y) (x + 2) (2 ℕ.* d) (ℕP.+-cancelʳ-≤ y _ _
      (subst₂ _≤_ (left x y) (right d x y) (ℕP.+-mono-≤ (ℕP.≤-trans (s≤s x≤) small) (ℕP.≤-trans (s≤s y≤) small))))
    where
    M = d ⊔ 2 ℕ.* y ⊔ 3 ℕ.* x
    x≤ : 3 ℕ.* x ≤ M
    x≤ = ℕP.m≤n⊔m (d ⊔ 2 ℕ.* y) (3 ℕ.* x)
    y≤ : 2 ℕ.* y ≤ M
    y≤ = ℕP.≤-trans (ℕP.m≤n⊔m d (2 ℕ.* y)) (ℕP.m≤m⊔n _ (3 ℕ.* x))
    separate : ∀ d y x → d + 2 ℕ.* y + 3 ℕ.* x ≡ (d + y + x) + (0 + 1 ℕ.* y + 2 ℕ.* x)
    separate = solve-∀
    small : suc M ≤ d + y + x
    small = ℕP.+-cancelʳ-≤ (0 + 1 ℕ.* y + 2 ℕ.* x) (suc M) (d + y + x) (ℕP.≤-trans h (ℕP.≤-reflexive (separate d y x)))
    left : ∀ x y → suc (3 ℕ.* x) + suc (2 ℕ.* y) ≡ x + 2 + (2 ℕ.* x + y) + y
    left = solve-∀
    right : ∀ d x y → (d + y + x) + (d + y + x) ≡ 2 ℕ.* d + (2 ℕ.* x + y) + y
    right = solve-∀

  -- g = 0: deg f³ = 3 deg f.
  cube : ∀ x → 1 ≤ x → x + 2 ≤ 2 ℕ.* (3 ℕ.* x)
  cube (suc x) _ = subst₂ _≤_ (left x) (right x) (ℕP.m≤m+n (x + 3) (5 ℕ.* x + 3))
    where
    left : ∀ x → x + 3 ≡ suc x + 2
    left = solve-∀
    right : ∀ x → x + 3 + (5 ℕ.* x + 3) ≡ 2 ℕ.* (3 ℕ.* suc x)
    right = solve-∀

  positive : ∀ {f x} → ¬ Zero (f ′) → Degree f x → 1 ≤ x
  positive {x = zero} nz F = ⊥-elim (nz (below-zero (deriv-below (degree-below F))))
  positive {x = suc x} nz F = s≤s z≤n

davenport : ∀ {f g x} → 3 ×ᴺ 1# ≢ 0# → Coprime f g → Degree f x → ¬ Zero (f ′) →
  ∃ λ d → Degree (power f 3 +ₚ (-ₚ power g 2)) d × x + 2 ≤ 2 ℕ.* d
davenport {f} {g} {x} 3≢0 fg F f′≢0 = cases (view g) (view δ)
  where
  f³ = power f 3
  g² = power g 2
  δ = f³ +ₚ (-ₚ g²)
  sum : δ +ₚ g² ≈ₚ f³
  sum = P.solve 2 (λ u v → u P.:- v P.:+ v P.:= u) ≈-refl f³ g²
  coprime : Coprime f³ g²
  coprime = coprime-pow 3 2 fg
  nonzero : ¬ Zero (W δ g²)
  nonzero z = f′≢0 (deriv-root {f} 2 3≢0 (proj₁ (W-zero {f³} {g²} coprime (≈-trans (W-sumˡ {δ} {g²} {f³} sum) z))))
  one : ∀ p → const 1# ∣ p
  one p = divides p (≈-sym (*-identityʳ p))
  cases : View g → View δ → ∃ λ d → Degree δ d × x + 2 ≤ 2 ℕ.* d
  cases (zero-poly z) _ = 3 ℕ.* x , degree-cong f³≈δ (degree-power 3 F) , cube x (positive {f} f′≢0 F)
    where
    f³≈δ : f³ ≈ₚ δ
    f³≈δ = ≈-trans (≈-sym (+-identityʳₚ f³)) (+-cong (≈-refl {f³}) (≈-sym (neg-cong (zero-* (power g 1) z))))
  cases (degree _ _ _) (zero-poly z) = ⊥-elim (nonzero (W-zeroˡ g² z))
  cases (degree y G _) (degree d D _) = d , D , combine d y x
    (bound sum (coprime-difference sum (coprime-sym coprime)) nonzero D (degree-power 2 G) (degree-power 3 F)
      (degree-power 0 F) (degree-power 1 G) (degree-power 2 F)
      (one δ) (one (δ ′)) (power-∣ g 1) (power-∣-deriv g 1) (power-∣ f 2) (power-∣-deriv f 2))

-- Characteristic 0: every nonconstant f.
davenport₀ : (∀ n → suc n ×ᴺ 1# ≢ 0#) → ∀ {f g x} → Coprime f g → Degree f x → 1 ≤ x →
  ∃ λ d → Degree (power f 3 +ₚ (-ₚ power g 2)) d × x + 2 ≤ 2 ℕ.* d
davenport₀ char0 {f} {x = suc x} fg F _ = davenport (char0 2) fg F (λ z → char0 x (deriv-zero-coeff {f} z x (leading F)))
