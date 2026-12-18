{-# OPTIONS --safe --without-K #-}
-- Over ℤ with f = g = 1 + X at a = 1: D⁽¹⁾(f²)(1) = 4 = f(1)·D⁽¹⁾g(1) + D⁽¹⁾f(1)·g(1).
module Algebra.Polynomial.LeibnizExample where

open import Data.Integer.Base using (+_)
import Data.Integer.Base
import Data.Nat.Base
open import Data.Integer.Properties using (+-*-isCommutativeRing)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Polynomial.Base +-*-isCommutativeRing using (coeff; _*ₚ_)
open import Algebra.Polynomial.Taylor +-*-isCommutativeRing using (taylor)
open import Algebra.Polynomial.Leibniz +-*-isCommutativeRing using (up)

f = + 1 ∷ + 1 ∷ []

_ : coeff (taylor (+ 1) (f *ₚ f)) 1 ≡ + 4
_ = refl

_ : up 1 (λ i → coeff (taylor (+ 1) f) i Data.Integer.Base.* coeff (taylor (+ 1) f) (1 Data.Nat.Base.∸ i)) ≡ + 4
_ = refl
