{-# OPTIONS --safe --without-K #-}
-- Vanishing derivatives and Wronskians over a discrete field.
--
--   * p′ = 0 forces j·1 = 0 for every j ≥ 1 such that the coefficient of X^j in p is not 0 (`deriv-zero-coeff`).
--   * p ∣ p′ only if p′ = 0, because deg p′ < deg p (`divides-deriv`).
--   * If a and b are coprime and W(a, b) = 0, then a′ = 0 and b′ = 0 (`W-zero`): a b′ = a′ b gives a ∣ a′.
--   * If n·1 ≠ 0 and (pⁿ)′ = 0, then p′ = 0 (`deriv-root`).
--   * If p′ = 0 and P ≥ 1 is least with P·1 = 0, then only exponents divisible by P occur in p (`deriv-zero-support`).
-- Reference: N. Snyder, "An alternate proof of Mason's theorem", Elem. Math. 55 (2000), 93–94.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b) `IsCoprime.wronskian_eq_zero_iff`
--   (Mathlib/RingTheory/Polynomial/Wronskian.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.VanishingDerivative {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Congruence isField using (Coprime; coprime-sym; power)
open import Algebra.Polynomial.CoprimeDivisors isField using (coprime-cancel; ∣-·; ∣-resp; ∣-refl; ∣-*ʳ)
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
open import Algebra.Polynomial.Derivative isField
open import Algebra.Polynomial.Wronskian isField
import Algebra.Polynomial.DegreeBound isField as Bound
open Bound.Decidable _≟_ using (degree-below; below-degree)
open Bound.Decidable.Field _≟_ inverse using (integral; degree-∣; degree-power)
open import Algebra.Polynomial.Degree isField _≟_ using (module Domain)
open Domain integral using (degree-*; degree-·)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (semiring; +-identityʳ; zeroʳ) renaming (*-comm to *-commᴬ; *-identityˡ to *-idˡᴬ)
open import Algebra.Properties.Semiring.Mult semiring using (×-assoc-*; ×-homo-+; ×-assocˡ) renaming (_×_ to infixr 8 _×ᴺ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s)
open import Data.Nat.DivMod using (_%_; _/_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Nat.Divisibility using (m%n≡0⇒n∣m) renaming (_∣_ to _∣ᴺ_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using ([])
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)

-- n·x = (n·1) x.
multiple-* : ∀ n x → n ×ᴺ x ≡ (n ×ᴺ 1#) * x
multiple-* n x = sym (trans (×-assoc-* n 1# x) (cong (n ×ᴺ_) (*-idˡᴬ x)))

deriv-zero-coeff : ∀ {p} → Zero (p ′) → ∀ j → coeff p (suc j) ≢ 0# → suc j ×ᴺ 1# ≡ 0#
deriv-zero-coeff {p} z j nz with (suc j ×ᴺ 1#) ≟ 0#
... | yes e = e
... | no ne = ⊥-elim (integral ne nz (trans (sym (multiple-* (suc j) (coeff p (suc j)))) (trans (sym (coeff-deriv p j)) (at z j))))

divides-deriv : ∀ {p} → p ∣ p ′ → Zero (p ′)
divides-deriv {p} h with view p | view (p ′)
... | _ | zero-poly z = z
... | zero-poly z | degree _ _ _ = deriv-cong z
... | degree d D _ | degree e E _ = ⊥-elim (ℕP.<⇒≱ (below-degree E (deriv-below (degree-below D))) (degree-∣ D E h))

W-zero : ∀ {a b} → Coprime a b → Zero (W a b) → Zero (a ′) × Zero (b ′)
W-zero {a} {b} C z = half C z , half (coprime-sym C) (≈-trans (W-swap a b) (neg-cong z))
  where
  half : ∀ {a b} → Coprime a b → Zero (W a b) → Zero (a ′)
  half {a} {b} C z = divides-deriv (coprime-cancel C (divides (b ′)
    (≈-trans (*-comm b (a ′)) (≈-trans (≈-sym (sub-zero (a *ₚ b ′) (a ′ *ₚ b) z)) (*-comm a (b ′))))))

------------------------------------------------------------------------
-- Powers.

-- pᵐ divides pᵐ⁺¹ and its derivative.
power-∣ : ∀ p m → power p m ∣ power p (suc m)
power-∣ p m = divides p ≈-refl

power-∣-deriv : ∀ p m → power p m ∣ power p (suc m) ′
power-∣-deriv p m = ∣-resp (≈-sym (deriv-power p m)) (∣-· (suc m ×ᴺ 1#) (∣-*ʳ (p ′) ∣-refl))

deriv-root : ∀ {p} m → suc m ×ᴺ 1# ≢ 0# → Zero (power p (suc m) ′) → Zero (p ′)
deriv-root {p} m k≢0 z with view p | view (p ′)
... | _ | zero-poly z′ = z′
... | zero-poly zp | degree _ _ _ = deriv-cong zp
... | degree d D _ | degree e E _ = ⊥-elim (degree-nonzero (degree-· k≢0 (degree-* (degree-power m D) E))
    (≈-trans (≈-sym (deriv-power p m)) z))

------------------------------------------------------------------------
-- The least positive multiple of 1 that vanishes.

record LeastZero (m : ℕ) : Set where
  constructor least-zero
  field
    vanishes : suc m ×ᴺ 1# ≡ 0#
    minimal : ∀ i → i < m → suc i ×ᴺ 1# ≢ 0#
open LeastZero public

search : ∀ n → (∀ i → i < n → suc i ×ᴺ 1# ≢ 0#) ⊎ ∃ LeastZero
search zero = inj₁ λ i ()
search (suc n) with search n
... | inj₂ found = inj₂ found
... | inj₁ none with (suc n ×ᴺ 1#) ≟ 0#
...   | yes z = inj₂ (n , least-zero z none)
...   | no nz = inj₁ λ i i<1+n → case i (ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred i<1+n))
  where
  case : ∀ i → i < n ⊎ i ≡ n → suc i ×ᴺ 1# ≢ 0#
  case i (inj₁ lt) = none i lt
  case i (inj₂ refl) = nz

least-divides : ∀ {m} → LeastZero m → ∀ n → n ×ᴺ 1# ≡ 0# → suc m ∣ᴺ n
least-divides {m} L n z = m%n≡0⇒n∣m n (suc m) (remainder (n % suc m) (m%n<n n (suc m)) rest)
  where
  q = n / suc m
  multiple : (q ℕ.* suc m) ×ᴺ 1# ≡ 0#
  multiple = trans (sym (×-assocˡ 1# q (suc m))) (trans (cong (q ×ᴺ_) (vanishes L)) (trans (multiple-* q 0#) (zeroʳ _)))
  rest : (n % suc m) ×ᴺ 1# ≡ 0#
  rest = trans (sym (+-identityʳ _)) (trans (cong ((n % suc m) ×ᴺ 1# +_) (sym multiple))
    (trans (sym (×-homo-+ 1# (n % suc m) (q ℕ.* suc m))) (trans (cong (_×ᴺ 1#) (sym (m≡m%n+[m/n]*n n (suc m)))) z)))
  remainder : ∀ r → r < suc m → r ×ᴺ 1# ≡ 0# → r ≡ 0
  remainder zero _ _ = refl
  remainder (suc i) (s≤s lt) e = ⊥-elim (minimal L i lt e)

deriv-zero-support : ∀ {m p} → LeastZero m → Zero (p ′) → ∀ n → ¬ suc m ∣ᴺ n → coeff p n ≡ 0#
deriv-zero-support {p = p} L z n h with coeff p n ≟ 0#
... | yes e = e
deriv-zero-support L z zero h | no _ = ⊥-elim (h (least-divides L 0 refl))
deriv-zero-support {p = p} L z (suc j) h | no nz = ⊥-elim (h (least-divides L (suc j) (deriv-zero-coeff {p} z j nz)))
