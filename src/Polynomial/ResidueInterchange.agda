{-# OPTIONS --safe --cubical-compatible #-}
-- Interchange evaluation across the two axes of a coefficient matrix.
open import Algebra.Bundles using (CommutativeSemiring)
module Polynomial.ResidueInterchange {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; replicate)
import Data.Vec.Properties as V
open import Relation.Binary.PropositionalEquality as E using (cong)
open import Polynomial.Vector semiring using (eval; eval-cong; _^_)
open import Polynomial.ResidueSplit using (split; rows)
open import Polynomial.ResidueEvaluation semiring using (eval-split-blocks)
import Polynomial.LinearCombination R as L

private
  eval-zero : ∀ n x → eval (replicate n 0#) x ≈ 0#
  eval-zero zero x = refl
  eval-zero (suc n) x = trans (+-cong refl (*-cong refl (eval-zero n x)))
    (trans (+-cong refl (zeroʳ x)) (+-identityˡ 0#))

-- Evaluating the rows at x and then the result at y equals evaluating
-- each column at y and the resulting coefficient vector at x.
matrix-eval : ∀ {a k} (parts : Vec (Vec Carrier k) a) x y →
  eval (map (λ block → eval block x) (rows {a = a} {k = k} parts)) y ≈
  eval (map (λ part → eval part y) parts) x
matrix-eval {zero} {k} [] x y = trans
  (eval-cong (map (λ block → eval block x) (rows {a = zero} {k = k} [])) (replicate k 0#) point y)
  (eval-zero k y)
  where
  point : ∀ i → lookup (map (λ block → eval block x) (rows {a = zero} {k = k} [])) i ≈ lookup (replicate k 0#) i
  point i = trans (reflexive (V.lookup-map i (λ block → eval block x) (rows {a = zero} {k = k} [])))
    (trans (reflexive (cong (λ block → eval block x) (V.lookup∘tabulate _ i))) (sym (reflexive (V.lookup-replicate i 0#))))
matrix-eval {suc a} {k} (p ∷ ps) x y = trans
  (eval-cong (map (λ block → eval block x) (rows {a = suc a} {k = k} (p ∷ ps))) (L.combine x p tails) point y)
  (trans (L.eval-combine x p tails y) (+-cong refl (*-cong refl (matrix-eval ps x y))))
  where
  tails = map (λ block → eval block x) (rows {a = a} {k = k} ps)
  point : ∀ i → lookup (map (λ block → eval block x) (rows {a = suc a} {k = k} (p ∷ ps))) i ≈ lookup (L.combine x p tails) i
  point i = trans (reflexive (V.lookup-map i (λ block → eval block x) (rows {a = suc a} {k = k} (p ∷ ps))))
    (trans (reflexive (cong (λ block → eval block x) (V.lookup∘tabulate _ i)))
      (trans (+-cong refl (*-cong refl (sym (reflexive (cong (λ block → eval block x) (V.lookup∘tabulate _ i))))))
        (trans (+-cong refl (*-cong refl (sym (reflexive (V.lookup-map i (λ block → eval block x) (rows {a = a} {k = k} ps))))))
          (sym (reflexive (V.lookup-zipWith (λ u v → u + x * v) i p tails))))))

-- Standard general-arity residue decomposition.
eval-residues : ∀ {a k} (p : Vec Carrier (k Data.Nat.Base.* a)) x →
  eval p x ≈ eval (map (λ part → eval part (x ^ a)) (split {a = a} {k = k} p)) x
eval-residues {a} {k} p x = trans (eval-split-blocks {a = a} {k = k} p x)
  (matrix-eval (split {a = a} {k = k} p) x (x ^ a))
