{-# OPTIONS --safe --cubical-compatible #-}
-- Welch–Berlekamp quotient recovery from a monic solution of the equations.
-- Stanford CS250, Lecture 5, §1:
-- https://web.stanford.edu/class/archive/cs/cs250/cs250.1224/lectureNotes/Lecture5-compressed.pdf
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
module Polynomial.BerlekampWelchRecovery {c ℓ} (R : CommutativeRing c ℓ)
  (equal? : Decidable (CommutativeRing._≈_ R)) where

open CommutativeRing R
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.Vec.Base using (Vec)
open import Data.List.Base using (map; length)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality as Eq using (subst)
open import Polynomial.DenseLaws R
open import Polynomial.BatchEvaluation R using (Claims)
import Polynomial.Roots R as Roots
import Polynomial.Agreement R equal? as A
import Polynomial.Monic R as M
import Polynomial.MonicShortDivision R as Short
import Polynomial.BerlekampWelch R as BW
import Polynomial.BerlekampWelchDistance R equal? as Distance
import Polynomial.MonicDenseBridge R equal? as DenseBridge

module Recovery (no-zero-divisors : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#) where
  module D = Distance.Recovery no-zero-divisors
  module Bridge = DenseBridge.Bridge no-zero-divisors
  module Build = BW.Construct equal?

  -- A monic locator E has e lower coefficients g and top coefficient one.
  -- If Q and E satisfy the received equations and p has at most e errors,
  -- bounded monic division of Q by E recovers p and zero remainder.
  recover : ∀ {d e} (q : Poly (d N.+ e)) (p : Poly d) (g : Vec Carrier e)
    (cs : Claims) → Roots.Distinct (map proj₁ cs) →
    All (λ c′ → eval q (proj₁ c′) ≈ proj₂ c′ * eval (Bridge.monic g) (proj₁ c′)) cs →
    length (Build.errors p cs) N.≤ e → (d N.+ e) N.+ e N.< length cs →
    M._≋_ (Short.quotient {n = N.suc d} g (toVec q)) (toVec p) ×
    M._≋_ (Short.remainder {n = N.suc d} g (toVec q)) (M.zeros e)
  recover {d} {e} q p g cs distinct equations errors≤e many =
    Short.recover g (toVec q) (toVec p) (M.≋-trans product-eq (M.≋-sym q-eq))
    where
    points = map proj₁ cs
    enough : d N.+ e N.< length points
    enough = subst (d N.+ e N.<_) (Eq.sym (LP.length-map proj₁ cs))
      (NP.≤-<-trans (NP.m≤m+n (d N.+ e) e) many)
    product-eq = Bridge.coefficients g p points distinct enough
    q-eq = A.zero-difference-coefficients q (mulP p (Bridge.monic g))
      (D.product-unique q p (Bridge.monic g) cs distinct equations errors≤e many)
