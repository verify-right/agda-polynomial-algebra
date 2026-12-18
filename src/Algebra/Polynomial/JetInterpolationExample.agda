{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₇, take the points 1 (jet order 2) and 2 (jet order 1), total 3.
--   * Every polynomial with at most 3 coefficients whose jets vanish there
--     is zero (`determined`, an instance of `zero-of-jets`).
--   * The count is sharp: g = (X − 1)²(X − 2) has 4 coefficients, the same
--     vanishing jets (`g-jets`), and is nonzero.
module Algebra.Polynomial.JetInterpolationExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 5F)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Product.Base using (_,_; _×_)
open import Relation.Nullary using (¬?)
open import Relation.Nullary.Decidable using (from-yes; _→?_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing)
open import Algebra.Polynomial.Base isCommutativeRing
open import Algebra.Polynomial.Degree isCommutativeRing _≟_ using (Zero)
open import Algebra.Polynomial.JetInterpolation isCommutativeRing _≟_

integral : ∀ {a b : Fin 7} → a ≢ 0F → b ≢ 0F → a * b ≢ 0F
integral {a} {b} = from-yes (all? λ a → all? λ b → ¬? (a ≟ 0F) →? ¬? (b ≟ 0F) →? ¬? (a * b ≟ 0F)) a b

open Domain (λ ()) integral

points : List (Fin 7 × ℕ)
points = (1F , 2) ∷ (2F , 1) ∷ []

determined : ∀ f → length f ≤ 3 → All (JetZero f) points → Zero f
determined f le jets = zero-of-jets f points le (((λ ()) ∷ []) ∷ [] ∷ []) jets

-- g = (X − 1)²(X − 2) = 5 + 5X + 3X² + X³.
g : Poly
g = 5F ∷ 5F ∷ 3F ∷ 1F ∷ []

g-jets : All (JetZero g) points
g-jets = (λ { zero _ → refl ; (suc zero) _ → refl ; (suc (suc k)) (s≤s (s≤s ())) })
       ∷ (λ { zero _ → refl ; (suc k) (s≤s ()) }) ∷ []
