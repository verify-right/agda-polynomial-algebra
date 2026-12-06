{-# OPTIONS --safe --cubical-compatible #-}
module Polynomial.MonicShortDivisionExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as Z
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Polynomial.Monic Z.+-*-commutativeRing as M
import Polynomial.MonicShortDivision Z.+-*-commutativeRing as Short

g : Vec ℤ 1
g = -[1+ 0 ] ∷ []
w : Vec ℤ 3
w = -[1+ 0 ] ∷ -[1+ 0 ] ∷ + 2 ∷ []
q : Vec ℤ 2
q = + 1 ∷ + 2 ∷ []

-- (−1−X+2X²)/(X−1) = 1+2X, with remainder zero.
product : M._≋_ (M.compose g q (M.zeros 1)) w
product = M.≋-refl

quotient-correct : M._≋_ (Short.quotient {n = 2} g w) q
quotient-correct = proj₁ (Short.recover g w q product)

remainder-correct : M._≋_ (Short.remainder {n = 2} g w) (M.zeros 1)
remainder-correct = proj₂ (Short.recover g w q product)
