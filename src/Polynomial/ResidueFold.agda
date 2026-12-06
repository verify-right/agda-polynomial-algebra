{-# OPTIONS --safe --cubical-compatible #-}
-- General-arity coefficient folding, with no division or root assumptions.
-- See Haböck, "A summary on the FRI low degree test",
-- https://eprint.iacr.org/2022/1216, §3.1.
open import Algebra.Bundles using (CommutativeSemiring)
module Polynomial.ResidueFold {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
import Data.Nat.Base as N
open import Data.Vec.Base using (Vec; map)
open import Polynomial.Vector semiring using (eval; _^_)
open import Polynomial.ResidueSplit using (split; rows)
open import Polynomial.ResidueEvaluation semiring using (eval-split-blocks)
open import Polynomial.ResidueInterchange R using (matrix-eval)

-- The coefficient of Y^i is Σⱼ α^j times coefficient i of part j.
fold : ∀ {a k} → Carrier → Vec Carrier (k N.* a) → Vec Carrier k
fold {a} {k} α p = map (λ block → eval block α) (rows {a = a} {k = k} (split {a = a} {k = k} p))

eval-fold : ∀ {a k} (α : Carrier) (p : Vec Carrier (k N.* a)) y →
  eval (fold {a = a} {k = k} α p) y ≈
  eval (map (λ part → eval part y) (split {a = a} {k = k} p)) α
eval-fold {a} {k} α p y = matrix-eval (split {a = a} {k = k} p) α y

-- Substituting α=x and y=x^a reconstructs the original evaluation.
self-fold : ∀ {a k} (p : Vec Carrier (k N.* a)) x →
  eval p x ≈ eval (fold {a = a} {k = k} x p) (x ^ a)
self-fold {a} {k} p x = eval-split-blocks {a = a} {k = k} p x
