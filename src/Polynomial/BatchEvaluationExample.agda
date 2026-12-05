{-# OPTIONS --safe --cubical-compatible #-}
module Polynomial.BatchEvaluationExample where

open import Data.Integer.Base using (ℤ; +_; _+_; _*_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.BatchEvaluation ZP.+-*-commutativeRing using (numerator; vanishing)

-- p(x) = x², claims p(1) = 1 and p(2) = 4: N = (x² − 1)(x − 2) + (x − 1)(x² − 4)
-- = (x − 1)(x − 2)(2x + 3), so N/A = 2x + 3 is a polynomial.
p : ℤ → ℤ
p x = x * x

honest : numerator p ((+ 1 , + 1) ∷ (+ 2 , + 4) ∷ []) (+ 5) ≡ (+ 13) * vanishing ((+ 1 , + 1) ∷ (+ 2 , + 4) ∷ []) (+ 5)
honest = refl

-- A false claim p(2) = 5: N(2) = (4 − 5)·(2 − 1) ≠ 0 = v(2)·A(2) for every v.
cheat : numerator p ((+ 1 , + 1) ∷ (+ 2 , + 5) ∷ []) (+ 2) ≡ -[1+ 0 ]
cheat = refl
