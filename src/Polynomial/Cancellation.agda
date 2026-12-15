{-# OPTIONS --safe --without-K #-}
-- Cancellation of a nonzero integer in ℤ[x₀,…,x_{n−1}]: embed m · F ≈ embed m · G implies F ≈ G, for m ≠ 0.
-- If a constant c is cancellable in R then const c is cancellable in R[X], by comparing coefficients
-- (`const-cancel`); induction on the number of variables starts from cancellation of m in ℤ (`Data.Integer.Properties.*-cancelˡ-≡`).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Cancellation where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Base using (ℤ)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Polynomial.ListRing as LR
import Polynomial.Multivariate as MV

module _ {c ℓ} (R : CommutativeRing c ℓ) (a : CommutativeRing.Carrier R)
  (cancel : ∀ x y → CommutativeRing._≈_ R (CommutativeRing._*_ R a x) (CommutativeRing._*_ R a y) → CommutativeRing._≈_ R x y) where
  private
    module R = CommutativeRing R
    module L = LR R
  open L using (coeffs; at; coeff-·; const; _*ₚ_; _≈ₚ_; _·_)

  -- a·p ≈ₚ a·q implies p ≈ₚ q.
  scalar-cancel : ∀ p q → (a · p) ≈ₚ (a · q) → p ≈ₚ q
  scalar-cancel p q e = coeffs λ k → cancel _ _ (R.trans (R.sym (coeff-· a p k)) (R.trans (at e k) (coeff-· a q k)))

  const-times : ∀ p → (const a *ₚ p) ≈ₚ (a · p)
  const-times p = L.≈-trans (L.*-comm (const a) p) (L.*-const p a)

  const-cancel : ∀ p q → (const a *ₚ p) ≈ₚ (const a *ₚ q) → p ≈ₚ q
  const-cancel p q e = scalar-cancel p q (L.≈-trans (L.≈-sym (const-times p)) (L.≈-trans e (const-times q)))

-- Nonzero integers are cancellable in ℤ[x₀,…,x_{n−1}].
open MV ℤP.+-*-commutativeRing using (Multi; embed)

multi-cancel : ∀ n (m : ℤ) → ¬ (m ≡ + 0) → ∀ x y →
  CommutativeRing._≈_ (Multi n) (CommutativeRing._*_ (Multi n) (embed n m) x) (CommutativeRing._*_ (Multi n) (embed n m) y) →
  CommutativeRing._≈_ (Multi n) x y
multi-cancel zero m nz x y e = ℤP.*-cancelˡ-≡ m x y {{Data.Integer.Base.≢-nonZero nz}} e
multi-cancel (suc n) m nz x y e = const-cancel (Multi n) (embed n m) (multi-cancel n m nz) x y e
