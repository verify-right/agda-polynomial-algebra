{-# OPTIONS --safe --without-K #-}
-- In ℤ[x₀,x₁,x₂]: x₀x₂ has squarefree coefficient 1 at supp [0,2] = (1,0,1) and 0 at every other b ∈ {0,1}³;
-- x₀·x₀ has coefficient 0 everywhere (it is not squarefree; `Distinct` fails). Checked by evaluation (refl).
module Polynomial.SquarefreeCoefficientExample where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.SquarefreeCoefficient +-*-commutativeRing

open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec)

K : Vec (Fin 3) 2
K = zero ∷ suc (suc zero) ∷ []

self : sq 3 (xK {3} K) (supp K) ≡ + 1
self = refl

other : sq 3 (xK {3} K) (true ∷ true ∷ true ∷ []) ≡ + 0
other = refl

other′ : sq 3 (xK {3} K) (true ∷ false ∷ false ∷ []) ≡ + 0
other′ = refl

square : sq 3 (xK {3} (zero ∷ zero ∷ [])) (true ∷ false ∷ false ∷ []) ≡ + 0
square = refl
