{-# OPTIONS --safe --cubical-compatible #-}
module Polynomial.BerlekampWelchRecoveryExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as Z
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl)
open import Polynomial.DenseLaws Z.+-*-commutativeRing using (toVec)
import Polynomial.Monic Z.+-*-commutativeRing as M
import Polynomial.MonicShortDivision Z.+-*-commutativeRing as Short
import Polynomial.BerlekampWelchRecovery Z.+-*-commutativeRing Z._≟_ as BW
open import Polynomial.BerlekampWelchDistanceExample using (p; q; cs; distinct)
module Recovery = BW.Recovery (λ a b → Z.i*j≡0⇒i≡0∨j≡0 a)

g : Vec ℤ 1
g = -[1+ 0 ] ∷ []

-- Four evaluations with one error recover 1+2X from Q=(1+2X)(X−1).
result = Recovery.recover q p g cs distinct (refl All.∷ refl All.∷ refl All.∷ refl All.∷ All.[])
  (s≤s z≤n) (s≤s (s≤s (s≤s (s≤s z≤n))))

quotient-correct : M._≋_ (Short.quotient {n = 2} g (toVec q)) (toVec p)
quotient-correct = proj₁ result

remainder-correct : M._≋_ (Short.remainder {n = 2} g (toVec q)) (M.zeros 1)
remainder-correct = proj₂ result
