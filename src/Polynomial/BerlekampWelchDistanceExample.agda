{-# OPTIONS --safe --cubical-compatible #-}
module Polynomial.BerlekampWelchDistanceExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _*_)
import Data.Integer.Properties as Z
open import Data.List.Base using ([]; _∷_; map)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.AllPairs as Pairs
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality using (refl)
open import Polynomial.Dense Z.+-*-commutativeRing using (Poly; con; _▹_; addP; negP; mulP)
open import Polynomial.BatchEvaluation Z.+-*-commutativeRing using (Claims)
import Polynomial.Roots Z.+-*-commutativeRing as Roots
import Polynomial.BerlekampWelchDistance Z.+-*-commutativeRing Z._≟_ as D
module Recovery = D.Recovery (λ a b → Z.i*j≡0⇒i≡0∨j≡0 a)

-- p=1+2X, E=X−1 and Q=pE. One of four values is corrupted.
p : Poly 1
p = + 1 ▹ con (+ 2)
e : Poly 1
e = -[1+ 0 ] ▹ con (+ 1)
q : Poly 2
q = -[1+ 0 ] ▹ -[1+ 0 ] ▹ con (+ 2)
cs : Claims
cs = ((+ 0 , + 1) ∷ (+ 1 , + 5) ∷ (+ 2 , + 5) ∷ (+ 3 , + 7) ∷ [])

distinct : Roots.Distinct (map proj₁ cs)
distinct = ((λ ()) All.∷ (λ ()) All.∷ (λ ()) All.∷ All.[]) Pairs.∷
  ((λ ()) All.∷ (λ ()) All.∷ All.[]) Pairs.∷ ((λ ()) All.∷ All.[]) Pairs.∷ All.[] Pairs.∷ Pairs.[]

-- 4 > 1+2·1 and the filtered error list has length 1.
example : Roots.Zero (addP q (negP (mulP p e)))
example = Recovery.product-unique q p e cs distinct (refl All.∷ refl All.∷ refl All.∷ refl All.∷ All.[])
  (s≤s z≤n) (s≤s (s≤s (s≤s (s≤s z≤n))))
