{-# OPTIONS --safe --without-K #-}
-- Polynomials are determined by enough Hasse jets at distinct points.
--
-- Over an integral domain with decidable equality, let f have N
-- coefficients and let a₁, …, a_k be distinct points with multiplicities
-- m₁, …, m_k, N ≤ Σ mᵢ. If the first mᵢ Taylor coefficients of f at aᵢ
-- vanish (the Hasse jet of order mᵢ), then f = 0 (`zero-of-jets`). Hence
-- two polynomials with N coefficients and the same jets agree
-- coefficientwise, so the jet map from coefficient vectors to jet tables
-- is injective.
-- Proof: vanishing jets give (X − aᵢ)^mᵢ ∣ f (`Taylor.jet⇒divides`); a
-- nonzero f of degree d < N would have Σ mᵢ ≤ d
-- (`Roots.Domain.multiplicity-bound`).
-- Hasse jets make the statement characteristic-free: no CharZero
-- hypothesis, unlike ordinary derivatives.
-- Constructive counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Hermite.lean, `jets_injective`
--   (there: ordinary iterated derivatives, CharZero field).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.JetInterpolation {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Degree isRing _≟_ using (Zero; view; zero-poly; degree)
import Algebra.Polynomial.Taylor isRing as Taylor
import Algebra.Polynomial.Roots isRing _≟_ as Roots
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; cong; subst)

private
  same-pow : ∀ p m → Taylor.pow p m ≡ Roots.pow p m
  same-pow p zero = refl
  same-pow p (suc m) = cong (p *ₚ_) (same-pow p m)

-- The jet of order m of f at a vanishes.
JetZero : Poly → A × ℕ → Set
JetZero f (a , m) = ∀ k → k < m → coeff (Taylor.taylor a f) k ≡ 0#

module Domain (1≢0 : 1# ≢ 0#) (integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#) where
  open Roots.Domain 1≢0 integral using (Distinct; total; multiplicity-bound)

  zero-of-jets : ∀ f rs → length f ≤ total rs → Distinct rs → All (JetZero f) rs → Zero f
  zero-of-jets f rs le distinct jets with view f
  ... | zero-poly z = z
  ... | degree d D lt = ⊥-elim (ℕP.<-irrefl refl
    (ℕP.<-≤-trans lt (ℕP.≤-trans le (multiplicity-bound rs D distinct (All.map jet-divides jets)))))
    where
    jet-divides : ∀ {r} → JetZero f r → Roots.pow (Roots.lin (proj₁ r)) (proj₂ r) ∣ f
    jet-divides {a , m} z = subst (_∣ f) (same-pow (Roots.lin a) m) (Taylor.jet⇒divides a f m z)
