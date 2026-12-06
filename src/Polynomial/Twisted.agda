{-# OPTIONS --safe --cubical-compatible #-}
-- Multiplication in R[X]/(X^n - c) on coefficient vectors of length n.
-- Coefficient i of the product is l_i + c·h_i, where l and h are the low
-- and high halves of the ordinary product. Special cases: c = -1 is the
-- negacyclic ring, c = 1 the cyclic group algebra, c = 0 the truncated
-- ring R[X]/(X^n). nf is a coefficient normal form as in Polynomial.Negacyclic.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Twisted {c ℓ} (R : CommutativeRing c ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; zipWith)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mul
open import Polynomial.Convolution R public
import Polynomial.LinearCombination commutativeSemiring as Linear

-- Folding a high half onto a low half with X^n = t.
fold : ∀ {n} → Carrier → Vec Carrier n → Vec Carrier n → Vec Carrier n
fold t = zipWith (λ a b → nf (a + t * b))

eval-fold : ∀ {n} t (as bs : Vec Carrier n) x → eval (fold t as bs) x ≈ eval as x + t * eval bs x
eval-fold t as bs x = trans (eval-cong (fold t as bs) (Linear.combine t as bs) point x)
  (Linear.eval-combine t as bs x)
  where
  import Data.Vec.Properties as V
  point : ∀ i → Data.Vec.Base.lookup (fold t as bs) i ≈ Data.Vec.Base.lookup (Linear.combine t as bs) i
  point i = trans (reflexive (V.lookup-zipWith (λ a b → nf (a + t * b)) i as bs))
    (trans (nf-correct _) (sym (reflexive (V.lookup-zipWith (λ a b → a + t * b) i as bs))))

-- At a root of X^n - t, folding does not change the value.
eval-twisted : ∀ {n} t (as bs : Vec Carrier n) x → x ^ n ≈ t →
  eval (fold t as bs) x ≈ eval (as ++ bs) x
eval-twisted t as bs x root = trans (eval-fold t as bs x)
  (trans (+-cong refl (*-cong (sym root) refl)) (sym (eval-append as bs x)))

mul : ∀ {n} → Carrier → Vec Carrier n → Vec Carrier n → Vec Carrier n
mul t a b = fold t (low a b) (high a b)

-- Evaluation at a root of X^n - t is multiplicative on R[X]/(X^n - t).
twisted-mul-eval : ∀ {n} t (a b : Vec Carrier n) x → x ^ n ≈ t →
  eval (mul t a b) x ≈ eval a x * eval b x
twisted-mul-eval t a b x root =
  trans (eval-twisted t (low a b) (high a b) x root) (full-convolution-eval a b x)
