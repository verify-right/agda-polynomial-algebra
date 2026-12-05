{-# OPTIONS --safe --cubical-compatible #-}
module Polynomial.HasseExample where

open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.Hasse +-*-commutativeSemiring using (shift; values)

-- p = 1 + 2X + 3X², a = 1: p(X + 1) = 6 + 8X + 3X².
shift-example : shift 1 (1 ∷ 2 ∷ 3 ∷ []) ≡ 6 ∷ 8 ∷ 3 ∷ []
shift-example = refl

-- The Hasse values at 1 are the same coefficients.
values-example : values 0 1 (1 ∷ 2 ∷ 3 ∷ []) ≡ 6 ∷ 8 ∷ 3 ∷ []
values-example = refl
