{-# OPTIONS --safe --cubical-compatible #-}
-- Product constraints at interpolation nodes and their one-point check.
--
-- Let x₁, …, x_m be nodes and Z = Πⱼ (X − xⱼ) (`Polynomial.Vanishing`).
-- Let p₁, p₂, p₃ have degrees ≤ a, b, e, with a + b ≤ m + n and e ≤ m + n.
-- The constraints p₁(xⱼ)·p₂(xⱼ) = p₃(xⱼ) for all j are replaced by a
-- quotient q of degree ≤ n and, at a challenge r, a claimed value v and
-- the two checks
--   p₁(r) = v   and   v·p₂(r) − p₃(r) − Z(r)·q(r) = 0     (`Accepts`).
--   * `constraints-iff`: over a ring without zero divisors and with
--     distinct nodes, the constraints hold iff p₁p₂ − p₃ = Z·q for some q
--     of degree ≤ n (as functions).
--   * `complete`: with that q, v = p₁(r) passes at every r.
--   * `accepts-root`, `root-accepts`: some v passes at r iff r is a root
--     of the discrepancy D = p₁p₂ − p₃ − Z·q, which has degree ≤ m + n.
--   * `violated-nonzero`: if a constraint fails at some node, D has a
--     nonzero coefficient, for every q.
--   * `accepting-bound`: then at most m + n distinct challenges pass.
-- SmallWood+ (Feneuil, Provin, Rivain, ePrint 2026/2880, §3.2) uses
-- a = m, b = e = n = m − 1, so D has degree ≤ 2m − 1. The same check is
-- the quotient argument of polynomial IOPs, e.g. PLONK (Gabizon, Williamson,
-- Ciobotaru, ePrint 2019/953, §5).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.QuotientCheck {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Polynomial.DenseLaws R
open import Polynomial.Vanishing R hiding (module IntegralDomain)
import Polynomial.Vanishing R as Vanishing
import Polynomial.Roots R as Roots
open Roots using (Distinct; Zero; zero-evaluates)
import Data.Nat.Base as N
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any as Any using (Any; here; there)
import Relation.Binary.PropositionalEquality as Eq
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥)
open import Level using (_⊔_)
open import Relation.Binary.Reasoning.Setoid setoid
import Algebra.Properties.Ring ring as RingP

private
  -- An element of xs satisfying P, with its membership.
  witness : ∀ {p} {P : Carrier → Set p} {xs} → Any P xs → Σ Carrier (λ x → Any (x ≈_) xs × P x)
  witness (here p) = _ , here refl , p
  witness (there i) with witness i
  ... | x , m , p = x , there m , p

  minus-zero : ∀ u w → w ≈ 0# → u - w ≈ u
  minus-zero u w w0 = trans (+-cong refl (trans (-‿cong w0) RingP.-0#≈0#)) (+-identityʳ u)

module Constraints {a b e n} (xs : List Carrier) (p₁ : Poly a) (p₂ : Poly b) (p₃ : Poly e)
  (deg₁₂ : a N.+ b N.≤ length xs N.+ n) (deg₃ : e N.≤ length xs N.+ n) where

  -- p₁(x)·p₂(x) = p₃(x).
  Holds : Carrier → Set ℓ
  Holds x = eval p₁ x * eval p₂ x ≈ eval p₃ x

  -- p₁p₂ − p₃, of degree ≤ m + n.
  error : Poly (length xs N.+ n)
  error = addP (pad deg₁₂ (mulP p₁ p₂)) (negP (pad deg₃ p₃))

  error-eval : ∀ y → eval error y ≈ eval p₁ y * eval p₂ y - eval p₃ y
  error-eval y = trans (add-eval (pad deg₁₂ (mulP p₁ p₂)) (negP (pad deg₃ p₃)) y)
    (+-cong (trans (pad-eval deg₁₂ (mulP p₁ p₂) y) (mul-eval p₁ p₂ y))
            (trans (neg-eval (pad deg₃ p₃) y) (-‿cong (pad-eval deg₃ p₃ y))))

  -- p₁p₂ − p₃ = Z·q as functions.
  Quotient : Poly n → Set (c ⊔ ℓ)
  Quotient q = ∀ y → eval p₁ y * eval p₂ y - eval p₃ y ≈ eval (vanishing xs) y * eval q y

  -- The verifier's two checks at challenge r with claimed value v.
  Accepts : Poly n → Carrier → Carrier → Set ℓ
  Accepts q r v = (eval p₁ r ≈ v) × (v * eval p₂ r - eval p₃ r - eval (vanishing xs) r * eval q r ≈ 0#)

  -- D = p₁p₂ − p₃ − Z·q.
  discrepancy : Poly n → Poly (length xs N.+ n)
  discrepancy q = addP error (negP (mulP (vanishing xs) q))

  discrepancy-eval : ∀ q y →
    eval (discrepancy q) y ≈ (eval p₁ y * eval p₂ y - eval p₃ y) - eval (vanishing xs) y * eval q y
  discrepancy-eval q y = trans (add-eval error (negP (mulP (vanishing xs) q)) y)
    (+-cong (error-eval y) (trans (neg-eval (mulP (vanishing xs) q) y) (-‿cong (mul-eval (vanishing xs) q y))))

  -- Honest completeness: the true value passes at every challenge.
  complete : ∀ q → Quotient q → ∀ r → Accepts q r (eval p₁ r)
  complete q h r = refl , trans (+-cong (h r) refl) (-‿inverseʳ _)

  -- Passing at r makes r a root of D.
  accepts-root : ∀ q r v → Accepts q r v → eval (discrepancy q) r ≈ 0#
  accepts-root q r v (v≈ , check) = trans (discrepancy-eval q r)
    (trans (+-cong (+-cong (*-cong v≈ refl) refl) refl) check)

  -- Conversely, at a root of D the true value passes.
  root-accepts : ∀ q r → eval (discrepancy q) r ≈ 0# → Accepts q r (eval p₁ r)
  root-accepts q r root = refl , trans (sym (discrepancy-eval q r)) root

  -- A failed constraint at a node makes D nonzero, whatever q is.
  violated-nonzero : Any (λ x → Holds x → ⊥) xs → ∀ q → Zero (discrepancy q) → ⊥
  violated-nonzero bad q zero with witness bad
  ... | x , node , fails = fails (subtract-zero _ _ (begin
    eval p₁ x * eval p₂ x - eval p₃ x
      ≈⟨ sym (minus-zero _ _ (trans (*-cong (vanishing-root xs node) refl) (zeroˡ _))) ⟩
    (eval p₁ x * eval p₂ x - eval p₃ x) - eval (vanishing xs) x * eval q x
      ≈⟨ sym (discrepancy-eval q x) ⟩
    eval (discrepancy q) x
      ≈⟨ zero-evaluates (discrepancy q) zero x ⟩
    0# ∎))

  module IntegralDomain (no-zero-divisors : ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#) where
    open Roots.IntegralDomain no-zero-divisors using (roots-bound)
    module V = Vanishing.IntegralDomain no-zero-divisors

    -- All constraints hold iff a quotient of degree ≤ n exists.
    constraints-iff : Distinct xs → (All Holds xs → Σ (Poly n) Quotient) × (Σ (Poly n) Quotient → All Holds xs)
    constraints-iff distinct = forward , backward
      where
      forward : All Holds xs → Σ (Poly n) Quotient
      forward holds with V.divide-roots xs error distinct
        (All.map (λ h → trans (error-eval _) (trans (+-cong h refl) (-‿inverseʳ _))) holds)
      ... | q , h = q , λ y → trans (sym (error-eval y)) (h y)

      backward : Σ (Poly n) Quotient → All Holds xs
      backward (q , h) = All.tabulate λ {x} node → subtract-zero _ _ (divisible-roots xs
        (λ y → eval p₁ y * eval p₂ y - eval p₃ y) (eval q) h (Any.map (λ { Eq.refl → refl }) node))

    -- If a constraint fails, at most m + n distinct challenges pass,
    -- for every quotient q and every claimed values.
    accepting-bound : Any (λ x → Holds x → ⊥) xs → ∀ q (rs : List Carrier) → Distinct rs →
      All (λ r → Σ Carrier (Accepts q r)) rs → length rs N.≤ length xs N.+ n
    accepting-bound bad q rs distinct passes = roots-bound (discrepancy q) (violated-nonzero bad q) rs distinct
      (All.map (λ (v , acc) → accepts-root q _ v acc) passes)
