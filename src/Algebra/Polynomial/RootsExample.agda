{-# OPTIONS --safe --without-K #-}
-- Polynomials over 𝔽₇ = ℤ/7.
--   * X⁷ and X take the same value at every point of 𝔽₇, but they are
--     different polynomials (`same-values`, `different`).
--   * g = (X − 1)²(X − 2) has degree 3; the roots 1 (multiplicity 2) and
--     2 (multiplicity 1) give 2 + 1 ≤ 3 (`bound`).
module Algebra.Polynomial.RootsExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_; ¬?)
open import Relation.Nullary.Decidable using (from-yes; from-no; _→?_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing)
open import Algebra.Polynomial.Base isCommutativeRing
open import Algebra.Polynomial.Degree isCommutativeRing _≟_ hiding (module Domain)
open import Algebra.Polynomial.Roots isCommutativeRing _≟_

integral : ∀ {a b : Fin 7} → a ≢ 0F → b ≢ 0F → a * b ≢ 0F
integral {a} {b} = from-yes (all? λ a → all? λ b → ¬? (a ≟ 0F) →? ¬? (b ≟ 0F) →? ¬? (a * b ≟ 0F)) a b

open Domain (λ ()) integral

X⁷ : Poly
X⁷ = 0F ∷ 0F ∷ 0F ∷ 0F ∷ 0F ∷ 0F ∷ 0F ∷ 1F ∷ []

same-values : ∀ x → eval X⁷ x ≡ eval X x
same-values = from-yes (all? λ x → eval X⁷ x ≟ eval X x)

different : ¬ (X⁷ ≈ₚ X)
different = from-no (X⁷ ≈? X)

g : Poly
g = pow (lin 1F) 2 *ₚ lin 2F

-- g = X³ − 4X² + 5X − 2 = X³ + 3X² + 5X + 5 in 𝔽₇.
g-coefficients : g ≈ₚ (5F ∷ 5F ∷ 3F ∷ 1F ∷ [])
g-coefficients = from-yes (g ≈? (5F ∷ 5F ∷ 3F ∷ 1F ∷ []))

g-degree : Degree g 3
g-degree = degree-* (pow-degree 1F 2) (lin-degree 2F)

bound : 2 ℕ.+ 1 ≤ 3
bound = multiplicity-bound ((1F , 2) ∷ (2F , 1) ∷ []) g-degree
  (((λ ()) ∷ []) ∷ [] ∷ [])
  (divides (lin 2F) (from-yes (g ≈? lin 2F *ₚ pow (lin 1F) 2))
   ∷ divides (pow (lin 1F) 2) (from-yes (g ≈? pow (lin 1F) 2 *ₚ pow (lin 2F) 1)) ∷ [])
