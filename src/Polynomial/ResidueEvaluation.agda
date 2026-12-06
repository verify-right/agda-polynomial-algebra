{-# OPTIONS --safe --cubical-compatible #-}
-- Evaluate residue-split polynomials using blocks of consecutive exponents.
open import Algebra.Bundles using (Semiring)
module Polynomial.ResidueEvaluation {c ℓ} (R : Semiring c ℓ) where

open Semiring R
import Data.Nat.Base as N
open import Data.Vec.Base using (Vec; map)
open import Relation.Binary.PropositionalEquality as E using (cong)
open import Polynomial.Vector R using (eval; _^_)
open import Polynomial.BlockEvaluation R using (eval-blocks)
open import Polynomial.ResidueSplit using (split; merge; merge-split; rows; concat-rows)

-- Evaluating each consecutive block at x produces the coefficients of a
-- polynomial evaluated at x^a. No commutativity or inverses are needed.
eval-merge : ∀ {a k} (parts : Vec (Vec Carrier k) a) x →
  eval (merge {a = a} {k = k} parts) x ≈
  eval (map (λ block → eval block x) (rows {a = a} {k = k} parts)) (x ^ a)
eval-merge {a} {k} parts x = trans
  (reflexive (cong (λ v → eval v x) (E.sym (concat-rows {a = a} {k = k} parts))))
  (eval-blocks (rows {a = a} {k = k} parts) x)

eval-split-blocks : ∀ {a k} (p : Vec Carrier (k N.* a)) x →
  eval p x ≈ eval (map (λ block → eval block x) (rows {a = a} {k = k} (split {a = a} {k = k} p))) (x ^ a)
eval-split-blocks {a} {k} p x = trans
  (reflexive (cong (λ v → eval v x) (E.sym (merge-split {a = a} {k = k} p))))
  (eval-merge (split {a = a} {k = k} p) x)
