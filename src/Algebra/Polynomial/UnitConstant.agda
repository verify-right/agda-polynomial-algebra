{-# OPTIONS --safe --without-K #-}
-- Units of K[X] over a field K are constants.
--
-- If 1 = s·h for polynomials s, h, then h = a for some a ∈ K. Proof: s and h are nonzero, and
-- deg(s·h) = deg s + deg h (`Degree.Domain.degree-*`) equals deg 1 = 0, so deg h = 0.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Nat.Properties using (m+n≡0⇒n≡0)
open import Data.Product.Base using (Σ; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
module Algebra.Polynomial.UnitConstant {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A (λ y → x ⊗ y ≡ 𝟙))
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
import Algebra.Polynomial.Degree isField _≟_ as Deg
open Deg using (Degree; degree-at; degree-cong; degree-unique; view; zero-poly; degree)

private
  module R = CommutativeRing Ring

-- a ≠ 0 and b ≠ 0 give a·b ≠ 0 in a field.
integral : ∀ {a b} → a ≢ 𝟘 → b ≢ 𝟘 → a ⊗ b ≢ 𝟘
integral {a} {b} a≢0 b≢0 ab≡0 with inverse a a≢0
... | (y , ay≡1) = b≢0 (trans (sym (R.*-identityˡ b))
  (trans (cong (λ z → z ⊗ b) (sym ay≡1))
  (trans (cong (λ z → z ⊗ b) (R.*-comm a y))
  (trans (R.*-assoc y a b)
  (trans (cong (λ z → y ⊗ z) ab≡0)
         (R.zeroʳ y))))))

open Deg.Domain integral using (degree-*)

-- The constant polynomial 𝟙 has degree 0.
one-degree : Degree (const 𝟙) 0
one-degree = degree-at nontrivial (λ { (suc _) _ → refl })

-- A polynomial of degree 0 is constant.
degree-zero⇒constant : ∀ {h} → Degree h 0 → Σ A (λ a → h ≈ₚ const a)
degree-zero⇒constant {h} D = coeff h 0 , coeffs λ
  { zero → refl
  ; (suc n) → above′ n }
  where
  above′ : ∀ n → coeff h (suc n) ≡ 0#
  above′ n = Deg.above D (suc n) (s≤s z≤n)

-- If 𝟙 = s·h then h is constant.
unit-const : ∀ {h s} → const 𝟙 ≈ₚ s *ₚ h → Σ A (λ a → h ≈ₚ const a)
unit-const {h} {s} e with view h | view s
... | zero-poly zh | _ = ⊥-elim (nontrivial (trans (at e 0) (at (≈-trans (*-comm s h) (zero-* s zh)) 0)))
... | degree _ _ _ | zero-poly zs = ⊥-elim (nontrivial (trans (at e 0) (at (zero-* h zs) 0)))
... | degree d D _ | degree j J _ = degree-zero⇒constant (subst (Degree h) d≡0 D)
  where
  top : Degree (const 𝟙) (j ℕ.+ d)
  top = degree-cong (≈-sym e) (degree-* J D)
  d≡0 : d ≡ 0
  d≡0 = m+n≡0⇒n≡0 j (degree-unique top one-degree)
