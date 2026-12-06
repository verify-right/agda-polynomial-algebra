{-# OPTIONS --safe --cubical-compatible #-}
module Polynomial.BerlekampWelchExample where

open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.Dense Z.+-*-commutativeRing using (Poly; con; _▹_; eval)
open import Polynomial.BerlekampWelch Z.+-*-commutativeRing using (locator; numerator; certificate)

-- p(X)=1+2X, with a corrupted value 5 at X=1. The locator is X−1.
p : Poly 1
p = + 1 ▹ con (+ 2)

open import Polynomial.BatchEvaluation Z.+-*-commutativeRing using (Claims)

errors : Claims
errors = ((+ 1 , + 5) ∷ [])

correct-point : eval (numerator p errors) (+ 0) ≡ (+ 1) * eval (locator errors) (+ 0)
correct-point = certificate p errors (+ 0) (+ 1) (inj₁ refl)

error-point : eval (numerator p errors) (+ 1) ≡ (+ 5) * eval (locator errors) (+ 1)
error-point = certificate p errors (+ 1) (+ 5) (inj₂ (here refl))

-- The error list is computable when equality on received values is decidable.
import Polynomial.BerlekampWelch Z.+-*-commutativeRing as BW
module Build = BW.Construct Z._≟_

claims : Claims
claims = ((+ 0 , + 1) ∷ (+ 1 , + 5) ∷ (+ 2 , + 5) ∷ [])

filtered : Build.errors p claims ≡ errors
filtered = refl

constructed-equation : eval (numerator p (Build.errors p claims)) (+ 1) ≡ (+ 5) * eval (locator (Build.errors p claims)) (+ 1)
constructed-equation = Build.equations p claims (Data.List.Relation.Unary.Any.there (here refl))
