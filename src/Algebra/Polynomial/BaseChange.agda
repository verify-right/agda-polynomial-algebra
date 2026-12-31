{-# OPTIONS --safe --without-K #-}
-- Coefficientwise change of base for polynomials over fields: the list map of a map h : A → B with h 0 = 0.
--
-- The map `map h` sends Σ aᵢ Xⁱ to Σ h(aᵢ) Xⁱ. Its coefficients are the images of the coefficients
-- (`map-coeff`), so a strict degree bound Below p n is carried to Below (map h p) n (`below-map`).
-- Neither additivity nor multiplicativity of h is used: the statements need only h 0 = 0. For a ring
-- homomorphism see `Polynomial.Map`.
--
-- Use: the base polynomial over F_q, mapped into an extension field F_{q^n} containing F_q.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

module Algebra.Polynomial.BaseChange {A B : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isA : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  {_⊕′_ _⊗′_ : B → B → B} {⊖′_ : B → B} {𝟘′ 𝟙′ : B}
  (isB : IsCommutativeRing _≡_ _⊕′_ _⊗′_ ⊖′_ 𝟘′ 𝟙′)
  (h : A → B) (h-zero : h 𝟘 ≡ 𝟘′)
  where

import Algebra.Polynomial.Base isA as PA
import Algebra.Polynomial.Base isB as PB
import Algebra.Polynomial.DegreeBound isA as DA
import Algebra.Polynomial.DegreeBound isB as DB

map-coeff : ∀ p i → PB.coeff (map h p) i ≡ h (PA.coeff p i)
map-coeff [] i = sym h-zero
map-coeff (a ∷ p) zero = refl
map-coeff (a ∷ p) (suc i) = map-coeff p i

below-map : ∀ {p n} → DA.Below p n → DB.Below (map h p) n
below-map {p} {n} B = DB.below (λ i le → trans (map-coeff p i) (trans (cong h (DA.vanish B i le)) h-zero))
