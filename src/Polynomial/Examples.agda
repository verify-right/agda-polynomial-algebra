{-# OPTIONS --safe --cubical-compatible #-}
-- Executable examples over the rational numbers of the standard library.
module Polynomial.Examples where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.Newton +-*-commutativeRing

private
  2ℚ 3ℚ 6ℚ 17ℚ : ℚ
  2ℚ = + 2 / 1
  3ℚ = + 3 / 1
  6ℚ = + 6 / 1
  17ℚ = + 17 / 1

-- p(X) = 1 + 2X + 3X², sampled at the nodes 0, 1, 2.
p : Vec ℚ 3
p = 1ℚ ∷ 2ℚ ∷ 3ℚ ∷ []

nodes : Vec ℚ 3
nodes = 0ℚ ∷ 1ℚ ∷ 2ℚ ∷ []

values : Fin 3 → ℚ
values zero = 1ℚ
values (suc zero) = 6ℚ
values (suc (suc zero)) = 17ℚ

-- Inverses of the node differences 1 - 0, 2 - 0 and 2 - 1.
units : Units nodes
units = (λ { zero → 1ℚ , refl ; (suc zero) → + 1 / 2 , refl })
      , (λ { zero → 1ℚ , refl })
      , (λ ())
      , tt

-- The samples really are values of p.
samples : eval p 0ℚ ≡ 1ℚ × eval p 1ℚ ≡ 6ℚ × eval p 2ℚ ≡ 17ℚ
samples = refl , refl , refl

-- Newton interpolation computes the coefficients of p.
coefficients : interpolate nodes units values ≡ p
coefficients = refl

-- Negacyclic multiplication over the integers: in ℤ[X]/(X⁴ + 1),
-- (1 + X³)(1 + 2X) = 1 + 2X + X³ + 2X⁴ = -1 + 2X + X³.
module NegacyclicExample where
  open import Data.Integer.Base using (ℤ; -[1+_])
  open import Data.Integer.Properties as ℤ using ()
  import Polynomial.Negacyclic ℤ.+-*-commutativeRing (λ x → x) (λ x → refl) as Z

  product : Z.mul (+ 1 ∷ + 0 ∷ + 0 ∷ + 1 ∷ []) (+ 1 ∷ + 2 ∷ + 0 ∷ + 0 ∷ [])
          ≡ -[1+ 0 ] ∷ + 2 ∷ + 0 ∷ + 1 ∷ []
  product = refl
