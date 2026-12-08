{-# OPTIONS --safe --cubical-compatible #-}
-- The vanishing polynomial of a list of nodes and division by it.
--
-- For nodes x₁, …, x_m let Z(X) = Πⱼ (X − xⱼ) (`vanishing`, degree ≤ m).
--   * `vanishing-root`: Z vanishes at every node (any commutative ring).
--   * `IntegralDomain.divide-roots`: over a ring without zero divisors, if
--     p has degree ≤ m + n and vanishes at m pairwise distinct nodes, then
--     p = Z·q for a q of degree ≤ n, as functions. q is computed by m
--     successive synthetic divisions (`Polynomial.Dense.quotient`); each
--     division by X − x₁ keeps the other nodes as roots because
--     (xⱼ − x₁)·q(xⱼ) = 0 and xⱼ − x₁ ≠ 0 (`Polynomial.Roots`).
--   * `IntegralDomain.roots-iff-divisible`: p vanishes at all nodes iff
--     p = Z·q for some q of degree ≤ n.
-- Equalities between polynomials are equalities of evaluations at every
-- point. Reference: Lang, *Algebra*, 3rd ed., Ch. IV, §1 (factor theorem
-- and its iteration over distinct roots).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Vanishing {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Polynomial.DenseLaws R
import Polynomial.Roots R as Roots
open Roots using (Distinct; factor-at-root)
import Data.Nat.Base as N
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥)
open import Relation.Binary.Reasoning.Setoid setoid

-- X − a.
linear : Carrier → Poly 1
linear a = (- a) ▹ con 1#

linear-eval : ∀ a y → eval (linear a) y ≈ y - a
linear-eval a y = trans (+-cong refl (*-identityʳ y)) (+-comm (- a) y)

-- Z(X) = Πⱼ (X − xⱼ).
vanishing : (xs : List Carrier) → Poly (length xs)
vanishing [] = con 1#
vanishing (x ∷ xs) = mulP (linear x) (vanishing xs)

vanishing-step : ∀ x xs y → eval (vanishing (x ∷ xs)) y ≈ (y - x) * eval (vanishing xs) y
vanishing-step x xs y = trans (mul-eval (linear x) (vanishing xs) y) (*-cong (linear-eval x y) refl)

-- Z(xⱼ) = 0 at every node.
vanishing-root : ∀ xs {y} → Any (y ≈_) xs → eval (vanishing xs) y ≈ 0#
vanishing-root (x ∷ xs) {y} (here y≈x) = trans (vanishing-step x xs y)
  (trans (*-cong (trans (+-cong y≈x refl) (-‿inverseʳ x)) refl) (zeroˡ _))
vanishing-root (x ∷ xs) {y} (there i) = trans (vanishing-step x xs y)
  (trans (*-cong refl (vanishing-root xs i)) (zeroʳ _))

-- A function of the form Z·q vanishes at every node.
divisible-roots : ∀ xs (f : Carrier → Carrier) (q : Carrier → Carrier) →
  (∀ y → f y ≈ eval (vanishing xs) y * q y) → ∀ {y} → Any (y ≈_) xs → f y ≈ 0#
divisible-roots xs f q h {y} i = trans (h y) (trans (*-cong (vanishing-root xs i) refl) (zeroˡ _))

private
  every-node : ∀ (xs : List Carrier) → All (λ x → Any (x ≈_) xs) xs
  every-node [] = []
  every-node (x ∷ xs) = here refl ∷ All.map there (every-node xs)

module IntegralDomain (no-zero-divisors : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#) where
  open Roots.IntegralDomain no-zero-divisors using (root-transfer)

  -- Divide p by X − x for each node x in turn.
  divide-roots : ∀ {n} xs (p : Poly (length xs N.+ n)) → Distinct xs → All (λ x → eval p x ≈ 0#) xs →
    Σ (Poly n) (λ q → ∀ y → eval p y ≈ eval (vanishing xs) y * eval q y)
  divide-roots [] p _ _ = p , λ y → sym (*-identityˡ (eval p y))
  divide-roots (x ∷ xs) p (fresh ∷ distinct) (root ∷ roots)
    with divide-roots xs (quotient p x) distinct
           (All.zipWith (λ (different , hy) → root-transfer p x _ root different hy) (fresh , roots))
  ... | q , h = q , λ y → begin
    eval p y                                          ≈⟨ factor-at-root p x y root ⟩
    (y - x) * eval (quotient p x) y                   ≈⟨ *-cong refl (h y) ⟩
    (y - x) * (eval (vanishing xs) y * eval q y)      ≈⟨ sym (*-assoc _ _ _) ⟩
    ((y - x) * eval (vanishing xs) y) * eval q y      ≈⟨ *-cong (sym (vanishing-step x xs y)) refl ⟩
    eval (vanishing (x ∷ xs)) y * eval q y            ∎

  -- p vanishes at m distinct nodes iff p = Z·q with deg q ≤ n.
  roots-iff-divisible : ∀ {n} xs (p : Poly (length xs N.+ n)) → Distinct xs →
    (All (λ x → eval p x ≈ 0#) xs → Σ (Poly n) (λ q → ∀ y → eval p y ≈ eval (vanishing xs) y * eval q y)) ×
    (Σ (Poly n) (λ q → ∀ y → eval p y ≈ eval (vanishing xs) y * eval q y) → All (λ x → eval p x ≈ 0#) xs)
  roots-iff-divisible xs p distinct =
    divide-roots xs p distinct ,
    λ (q , h) → All.map (divisible-roots xs (eval p) (eval q) h) (every-node xs)
