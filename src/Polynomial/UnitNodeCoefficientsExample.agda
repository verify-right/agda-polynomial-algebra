{-# OPTIONS --safe --without-K #-}
-- Over ℤ with nodes 0, 1 (difference 1, a unit): the coefficient of x in H = 3 + 5x is Σ_j N_{1j} H(θ_j).
module Polynomial.UnitNodeCoefficientsExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base using (_∷_; [])
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.UnitNodeCoefficients +-*-commutativeRing
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Sep; sep-cons; sep-nil)
open import Polynomial.ListRing +-*-commutativeRing using (eval)

θ : Fin 2 → ℤ
θ fz = + 0
θ (fs fz) = + 1

sep : Sep (θ fz ∷ θ (fs fz) ∷ [])
sep = sep-cons ((+ 1 , refl) All.∷ All.[]) (sep-cons All.[] sep-nil)

H : _
H = (+ 3) ∷ (+ 5) ∷ []

-- The Lagrange basis: L₀ = 1 − x, L₁ = x.
_ : N θ sep 1 fz ≡ -[1+ 0 ]
_ = refl
_ : N θ sep 1 (fs fz) ≡ + 1
_ = refl
_ : sumF (λ j → N θ sep 1 j Data.Integer.Base.* eval H (θ j)) ≡ + 5
_ = refl

-- N·V = I at k = 1, m = 1: Σ_j N_{1j} θ_j = 1.
_ : sumF (λ j → N θ sep 1 j Data.Integer.Base.* pow (θ j) 1) ≡ + 1
_ = refl
-- Σ_j N_{0j} θ_j = 0.
_ : sumF (λ j → N θ sep 0 j Data.Integer.Base.* pow (θ j) 1) ≡ + 0
_ = refl
