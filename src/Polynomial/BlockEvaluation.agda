{-# OPTIONS --safe --cubical-compatible #-}
-- Evaluating consecutive fixed-length coefficient blocks by Horner's rule.
open import Algebra.Bundles using (Semiring)
module Polynomial.BlockEvaluation {c ℓ} (R : Semiring c ℓ) where

open Semiring R
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_; concat; map)
open import Polynomial.Vector R using (eval; eval-append; _^_)

-- If each block has length a, successive blocks start a powers apart.
eval-blocks : ∀ {a k} (blocks : Vec (Vec Carrier a) k) x →
  eval (concat blocks) x ≈ eval (map (λ block → eval block x) blocks) (x ^ a)
eval-blocks [] x = refl
eval-blocks (block ∷ blocks) x = trans (eval-append block (concat blocks) x)
  (+-cong refl (*-cong refl (eval-blocks blocks x)))
