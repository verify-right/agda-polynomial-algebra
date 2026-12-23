{-# OPTIONS --safe --without-K #-}
-- Composition, Taylor expansion at a point and multiplicity by jets, over a
-- commutative ring with propositional equality.
--
-- The instance of `Polynomial.ListTaylor` at equality _≡_: definitions, theorems
-- and references are given there.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.Taylor {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing using (Ring)
open import Polynomial.ListTaylor Ring public
