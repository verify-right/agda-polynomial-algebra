{-# OPTIONS --safe --cubical-compatible #-}
module Polynomial.MonicDenseBridgeExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as Z
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base as L using (List; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.AllPairs as Pairs
open import Data.Nat.Base using (s≤s; z≤n)
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.DenseLaws Z.+-*-commutativeRing using (Poly; con; _▹_; toVec; mulP)
import Polynomial.Roots Z.+-*-commutativeRing as Roots
import Polynomial.MonicDenseBridge Z.+-*-commutativeRing Z._≟_ as B
module Bridge = B.Bridge (λ a b → Z.i*j≡0⇒i≡0∨j≡0 a)

g : Vec ℤ 1
g = -[1+ 0 ] ∷ []
p : Poly 1
p = + 1 ▹ con (+ 2)
points : List ℤ
points = (+ 0) L.∷ (+ 1) L.∷ (+ 2) L.∷ L.[]

distinct : Roots.Distinct points
distinct = ((λ ()) All.∷ (λ ()) All.∷ All.[]) Pairs.∷ ((λ ()) All.∷ All.[]) Pairs.∷ All.[] Pairs.∷ Pairs.[]

-- Both representations of (1+2X)(X−1) have the same coefficients.
example : PW.Pointwise _≡_ (Bridge.product-vector g p) (toVec (mulP p (Bridge.monic g)))
example = Bridge.coefficients g p points distinct (s≤s (s≤s (s≤s z≤n)))
