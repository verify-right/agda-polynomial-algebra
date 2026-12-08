{-# OPTIONS --safe --cubical-compatible #-}
-- First-order Hasse vanishing and synthetic division by X - r.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.HasseRoot {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; tail)
open import Polynomial.Hasse commutativeSemiring using (hasse)
open import Polynomial.Division R using (slopes; division; eval)

-- Any pointwise factorization by X - r makes r a root. This direction
-- permits a quotient of any length.
factor-zero : ∀ {m n} (p : Vec Carrier m) (q : Vec Carrier n) r →
  (∀ x → eval p x ≈ (x - r) * eval q x) → eval (hasse 0 p) r ≈ 0#
factor-zero p q r h = trans (h r) (trans (*-cong (-‿inverseʳ r) refl) (zeroˡ _))

-- The zero-order Hasse derivative vanishes exactly when the synthetic
-- quotient supplies the usual linear factor, as an identity on evaluations.
root-factor : ∀ {n} (p : Vec Carrier (suc n)) r →
  (eval (hasse 0 p) r ≈ 0# → ∀ x →
    eval p x ≈ (x - r) * eval (slopes (tail p) r) x) ×
  ((∀ x → eval p x ≈ (x - r) * eval (slopes (tail p) r) x) →
    eval (hasse 0 p) r ≈ 0#)
root-factor p r = forward , backward
  where
  forward : eval (hasse 0 p) r ≈ 0# → ∀ x →
    eval p x ≈ (x - r) * eval (slopes (tail p) r) x
  forward h x = trans (division p r x) (trans (+-cong h refl) (+-identityˡ _))

  backward : (∀ x → eval p x ≈ (x - r) * eval (slopes (tail p) r) x) →
    eval (hasse 0 p) r ≈ 0#
  backward = factor-zero p (slopes (tail p) r) r
