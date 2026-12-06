{-# OPTIONS --safe --cubical-compatible #-}
-- Coefficient-level folding in Haböck, "A summary on the FRI low degree
-- test", https://eprint.iacr.org/2022/1216, §3.1.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.FRIFold {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Vec.Base using (Vec)
open import Polynomial.Vector semiring using (eval)
open import Polynomial.ParitySplit commutativeSemiring using (double; even; odd)
import Polynomial.Twisted R (λ x → x) (λ _ → refl) as Twisted

-- The output has half as many coefficients as the input.
fold : ∀ {n} → Carrier → Vec Carrier (double n) → Vec Carrier n
fold α as = Twisted.fold α (even as) (odd as)

-- Evaluating the folded polynomial gives the random linear combination of
-- the even and odd coefficient polynomials, at any supplied point.
eval-fold : ∀ {n} (α : Carrier) (as : Vec Carrier (double n)) x →
  eval (fold α as) x ≈ eval (even as) x + α * eval (odd as) x
eval-fold α as x = Twisted.eval-fold α (even as) (odd as) x
