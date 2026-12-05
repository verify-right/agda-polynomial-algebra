{-# OPTIONS --safe --cubical-compatible #-}
-- A nonzero polynomial of degree ≤ d over a commutative ring without zero
-- divisors has at most d distinct roots (`roots-bound`), stated for any
-- list of pairwise distinct roots. No decidable equality is needed.
-- The proof divides by X − r at a root r (`Polynomial.DenseLaws.division`)
-- and transfers the other roots to the quotient.
-- Reference: Lang, *Algebra*, 3rd ed., Ch. IV, §1, Theorem 1.4.
-- Generalizes the decidable counting form in agda-nightstream
-- `Nightstream.PolynomialRoots.roots-bound`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
module Polynomial.Roots {c ℓ} (R : CommutativeRing c ℓ)
  (no-zero-divisors : ∀ a b → CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.0# R) →
    CommutativeRing._≈_ R a (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R b (CommutativeRing.0# R)) where

open CommutativeRing R
open import Polynomial.DenseLaws R
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)

Distinct : List Carrier → Set _
Distinct = AllPairs (λ a b → a ≈ b → ⊥)

-- All coefficients are zero.
Zero : ∀ {n} → Poly n → Set ℓ
Zero (con a) = a ≈ 0#
Zero (a ▹ p) = (a ≈ 0#) × Zero p

zero-evaluates : ∀ {n} (p : Poly n) → Zero p → ∀ x → eval p x ≈ 0#
zero-evaluates (con a) h x = h
zero-evaluates (a ▹ p) (a0 , p0) x = trans (+-cong a0 (*-cong refl (zero-evaluates p p0 x)))
  (trans (+-cong refl (zeroʳ x)) (+-identityˡ 0#))

private
  head-eval : ∀ {n} a (p : Poly n) r → Zero p → eval (a ▹ p) r ≈ a
  head-eval a p r p0 = trans (+-cong refl (*-cong refl (zero-evaluates p p0 r)))
    (trans (+-cong refl (zeroʳ r)) (+-identityʳ a))

-- At a root, a zero quotient forces every coefficient to be zero.
quotient-zero : ∀ {n} (p : Poly (suc n)) r → eval p r ≈ 0# → Zero (quotient p r) → Zero p
quotient-zero (a ▹ con b) r root b0 = trans (sym (head-eval a (con b) r b0)) root , b0
quotient-zero (a ▹ (b ▹ p)) r root (tail-root , q0) =
  trans (sym (head-eval a (b ▹ p) r tail-zero)) root , tail-zero
  where tail-zero = quotient-zero (b ▹ p) r tail-root q0

-- p(x) = (x − r)·q(x) at a root r.
factor-at-root : ∀ {n} (p : Poly (suc n)) r x → eval p r ≈ 0# → eval p x ≈ (x - r) * eval (quotient p r) x
factor-at-root p r x hr = trans (division p r x) (trans (+-cong hr refl) (+-identityˡ _))

-- Another root of p is a root of the quotient.
root-transfer : ∀ {n} (p : Poly (suc n)) r x → eval p r ≈ 0# → (r ≈ x → ⊥) →
  eval p x ≈ 0# → eval (quotient p r) x ≈ 0#
root-transfer p r x hr different hx with no-zero-divisors (x - r) (eval (quotient p r) x) (trans (sym (factor-at-root p r x hr)) hx)
... | inj₁ same with () ← different (sym (subtract-zero x r same))
... | inj₂ root = root

roots-bound : ∀ {d} (p : Poly d) → (Zero p → ⊥) → (xs : List Carrier) → Distinct xs →
  All (λ x → eval p x ≈ 0#) xs → length xs ≤ d
roots-bound p nonzero [] _ _ = z≤n
roots-bound (con a) nonzero (r ∷ xs) _ (root ∷ _) with () ← nonzero root
roots-bound {suc d} p nonzero (r ∷ xs) (fresh ∷ distinct) (root ∷ roots) =
  s≤s (roots-bound (quotient p r) (λ q0 → nonzero (quotient-zero p r root q0)) xs distinct
    (All.zipWith (λ (different , hx) → root-transfer p r _ root different hx) (fresh , roots)))

