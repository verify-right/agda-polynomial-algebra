{-# OPTIONS --safe --cubical-compatible #-}
module Polynomial.MonicEvaluationExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Vec.Base using (Vec; _∷_; []; _++_)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.Vector (CommutativeRing.semiring Z.+-*-commutativeRing) using (eval)
open import Polynomial.Monic Z.+-*-commutativeRing using (quotient; remainder)
open import Polynomial.MonicEvaluation Z.+-*-commutativeRing using (division-eval)

g : Vec ℤ 1
g = -[1+ 0 ] ∷ []
w : Vec ℤ 3
w = -[1+ 0 ] ∷ + 0 ∷ + 1 ∷ []

-- (X²−1) = (X+1)(X−1) + 0, evaluated at 2.
example : + 3 ≡ eval (quotient g w) (+ 2) * eval (g ++ (+ 1 ∷ [])) (+ 2) + eval (remainder g w) (+ 2)
example = division-eval g w (+ 2)
