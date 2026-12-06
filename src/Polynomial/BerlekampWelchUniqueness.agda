{-# OPTIONS --safe --cubical-compatible #-}
-- Root-bound uniqueness for the Welch–Berlekamp interpolation equations.
-- Stanford CS250, Lecture 5, §1:
-- https://web.stanford.edu/class/archive/cs/cs250/cs250.1224/lectureNotes/Lecture5-compressed.pdf
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.BerlekampWelchUniqueness {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Polynomial.DenseLaws R
import Polynomial.Roots R as Roots

module Unique (zero? : ∀ a → Dec (a ≈ 0#))
  (no-zero-divisors : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#) where

  private
    polynomial-zero? : ∀ {d} (p : Poly d) → Dec (Roots.Zero p)
    polynomial-zero? (con a) = zero? a
    polynomial-zero? (a ▹ p) with zero? a | polynomial-zero? p
    ... | yes az | yes pz = yes (az , pz)
    ... | no na | _ = no (λ { (az , _) → na az })
    ... | yes _ | no np = no (λ { (_ , pz) → np pz })

    difference : ∀ {d e} → Poly (d N.+ e) → Poly d → Poly e → Poly (d N.+ e)
    difference q p locator = addP q (negP (mulP p locator))

    difference-eval : ∀ {d e} (q : Poly (d N.+ e)) (p : Poly d) (locator : Poly e) x →
      eval (difference q p locator) x ≈ eval q x - eval p x * eval locator x
    difference-eval q p locator x = trans (add-eval q (negP (mulP p locator)) x)
      (+-cong refl (trans (neg-eval (mulP p locator) x) (-‿cong (mul-eval p locator x))))

    root : ∀ {d e} (q : Poly (d N.+ e)) (p : Poly d) (locator : Poly e) x →
      eval q x ≈ eval p x * eval locator x → eval (difference q p locator) x ≈ 0#
    root q p locator x agrees = trans (difference-eval q p locator x) (subtract-equal _ _ agrees)

  -- Agreement at more points than the degree forces q = p·locator
  -- coefficientwise, hence also at every evaluation point.
  difference-zero : ∀ {d e} (q : Poly (d N.+ e)) (p : Poly d) (locator : Poly e)
    (points : List Carrier) → Roots.Distinct points →
    All (λ x → eval q x ≈ eval p x * eval locator x) points →
    d N.+ e N.< length points → Roots.Zero (difference q p locator)
  difference-zero {d} {e} q p locator points distinct agrees many with polynomial-zero? (difference q p locator)
  ... | yes z = z
  ... | no nz = ⊥-elim (NP.<⇒≱ many (Roots.IntegralDomain.roots-bound no-zero-divisors
      (difference q p locator) nz points distinct (All.map (λ {x} → root q p locator x) agrees)))

  evaluations : ∀ {d e} (q : Poly (d N.+ e)) (p : Poly d) (locator : Poly e)
    (points : List Carrier) → Roots.Distinct points →
    All (λ x → eval q x ≈ eval p x * eval locator x) points →
    d N.+ e N.< length points → ∀ x → eval q x ≈ eval p x * eval locator x
  evaluations q p locator points distinct agrees many x = subtract-zero _ _
    (trans (sym (difference-eval q p locator x))
      (Roots.zero-evaluates (difference q p locator) (difference-zero q p locator points distinct agrees many) x))

  -- Correct positions turn the interpolation equations into the agreements
  -- used above. No assumption is made about the other received positions.
  received : ∀ {d e} (q : Poly (d N.+ e)) (p : Poly d) (locator : Poly e)
    (points : List Carrier) (received-value : Carrier → Carrier) → Roots.Distinct points →
    All (λ x → eval q x ≈ received-value x * eval locator x) points →
    All (λ x → eval p x ≈ received-value x) points →
    d N.+ e N.< length points → ∀ x → eval q x ≈ eval p x * eval locator x
  received q p locator points y distinct equations correct many =
    evaluations q p locator points distinct (All.zipWith (λ { (eq , ok) → combine eq ok }) (equations , correct)) many
    where
    combine : ∀ {x} → eval q x ≈ y x * eval locator x → eval p x ≈ y x →
      eval q x ≈ eval p x * eval locator x
    combine equation agreement = trans equation (*-cong (sym agreement) refl)

open import Relation.Binary.Definitions using (Decidable)
-- Expose the result in the coefficient-vector interface used by monic
-- polynomial division. Setoid equality need not be propositional equality.
module Coefficientwise (equal? : Decidable _≈_)
  (no-zero-divisors : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#) where
  import Polynomial.Agreement R equal? as A
  import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
  module U = Unique (λ a → equal? a 0#) no-zero-divisors

  coefficients : ∀ {d e} (q : Poly (d N.+ e)) (p : Poly d) (locator : Poly e)
    (points : List Carrier) → Roots.Distinct points →
    All (λ x → eval q x ≈ eval p x * eval locator x) points →
    d N.+ e N.< length points → PW.Pointwise _≈_ (toVec q) (toVec (mulP p locator))
  coefficients q p locator points distinct agrees many = A.zero-difference-coefficients q (mulP p locator)
    (U.difference-zero q p locator points distinct agrees many)
