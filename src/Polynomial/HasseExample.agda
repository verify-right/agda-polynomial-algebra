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

-- Over ℤ: p = (X − 1)² = 1 − 2X + X². Its Hasse values at 1 are 0, 0, 1,
-- so 1 is a zero of multiplicity 2 (`vanishing`).
module Integers where
  open import Data.Integer.Base using (+_; -[1+_])
  import Data.Integer.Properties as ZP
  open import Polynomial.Hasse ZP.+-*-commutativeSemiring using () renaming (values to valuesℤ)

  double-root : valuesℤ 0 (+ 1) (+ 1 ∷ -[1+ 1 ] ∷ + 1 ∷ []) ≡ + 0 ∷ + 0 ∷ + 1 ∷ []
  double-root = refl
