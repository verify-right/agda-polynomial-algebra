{-# OPTIONS --safe --without-K #-}
-- Univariate polynomials over a commutative ring with propositional equality.
--
-- The instance of `Polynomial.ListRing` at equality _≡_: definitions, laws and
-- references are given there. A polynomial is a list of coefficients, lowest
-- degree first; `_≈ₚ_` is equality of all coefficients.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.Base {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)

Ring : CommutativeRing _ _
Ring = record { isCommutativeRing = isRing }
open CommutativeRing Ring public
  using (_+_; _*_; -_; 0#; 1#)
-- `Polynomial.ListRing` also proves `X-shift` and `cons-decompose`.
open import Polynomial.ListRing Ring public hiding (X-shift; cons-decompose)
