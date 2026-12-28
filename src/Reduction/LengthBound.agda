{-# OPTIONS --safe --without-K #-}
-- The coefficients of a polynomial beyond the length of its list are zero.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.LengthBound {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.List.Base using ([]; _∷_; length)
open import Data.Nat.Base using (suc; s≤s)
open import Polynomial.UnitNodeVanishing R using (Lt)

Lt-length : ∀ p → Lt (length p) p
Lt-length []      i       _        = CommutativeRing.refl R
Lt-length (_ ∷ p) (suc i) (s≤s le) = Lt-length p i le
