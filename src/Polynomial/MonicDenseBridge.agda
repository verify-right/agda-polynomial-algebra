{-# OPTIONS --safe --cubical-compatible #-}
-- Relate monic composition to dense multiplication on a sufficiently large
-- set of distinct points, using the existing root-bound certificate.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
module Polynomial.MonicDenseBridge {c ℓ} (R : CommutativeRing c ℓ)
  (equal? : Decidable (CommutativeRing._≈_ R)) where

open CommutativeRing R
import Data.Nat.Base as N
open import Data.Vec.Base using (Vec; []; _∷_; _++_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality as Eq using (subst)
open import Polynomial.DenseLaws R
import Polynomial.Vector semiring as V
import Polynomial.Monic R as M
import Polynomial.MonicEvaluation R as ME
import Polynomial.Hasse commutativeSemiring as H
import Polynomial.Roots R as Roots
import Polynomial.BerlekampWelchUniqueness R as BW
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW

module Bridge (no-zero-divisors : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#) where
  module U = BW.Coefficientwise equal? no-zero-divisors

  product-vector : ∀ {d e} → Vec Carrier e → Poly d → Vec Carrier (N.suc d N.+ e)
  product-vector {e = e} g p = M.compose g (toVec p) (M.zeros e)

  monic : ∀ {e} → Vec Carrier e → Poly e
  monic [] = con 1#
  monic (a ∷ g) = a ▹ monic g

  monic-eval : ∀ {e} (g : Vec Carrier e) x → V.eval (g ++ (1# ∷ [])) x ≈ eval (monic g) x
  monic-eval [] x = trans (+-cong refl (zeroʳ x)) (+-identityʳ 1#)
  monic-eval (a ∷ g) x = +-cong refl (*-cong refl (monic-eval g x))

  -- Interpret both algorithms as the same polynomial function.
  product-eval : ∀ {d e} (g : Vec Carrier e) (p : Poly d) x →
    eval (fromVec (product-vector g p)) x ≈ eval p x * eval (monic g) x
  product-eval {e = e} g p x = trans (sym (eval-toVec (fromVec v) x))
    (trans (reflexive (Eq.cong (λ w → V.eval w x) (to-from v)))
    (trans (ME.compose-eval g (toVec p) (M.zeros e) x)
    (trans (+-cong (*-cong (eval-toVec p x) (monic-eval g x)) (H.eval-zeros e x))
      (+-identityʳ _))))
    where v = product-vector g p

  -- The product vectors agree coefficientwise once enough distinct points
  -- are available. This is the situation in the decoding distance theorem.
  coefficients : ∀ {d e} (g : Vec Carrier e) (p : Poly d) (points : List Carrier) →
    Roots.Distinct points → d N.+ e N.< length points →
    PW.Pointwise _≈_ (product-vector g p) (toVec (mulP p (monic g)))
  coefficients {d} {e} g p points distinct many = subst
    (λ v → PW.Pointwise _≈_ v (toVec (mulP p (monic g)))) (to-from (product-vector g p))
    (U.coefficients (fromVec (product-vector g p)) p (monic g) points distinct (all-points points) many)
    where
    all-points : ∀ xs → All (λ x → eval (fromVec (product-vector g p)) x ≈ eval p x * eval (monic g) x) xs
    all-points [] = All.[]
    all-points (x ∷ xs) = product-eval g p x All.∷ all-points xs
