{-# OPTIONS --safe --without-K #-}
-- `Polynomial.ListRing` for a commutative ring given by an `IsCommutativeRing` structure over propositional equality
-- (`Ring` is the bundled ring). Re-exports the interface under the names used by agda-math `Algebra.Polynomial`.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Polynomial.ListRing.Propositional {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Algebra.Bundles using (CommutativeRing)

Ring : CommutativeRing _ _
Ring = record { isCommutativeRing = isRing }

open import Polynomial.ListRing Ring public
open CommutativeRing Ring public using (_+_; _*_; -_; 0#; 1#)
