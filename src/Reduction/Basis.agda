{-# OPTIONS --safe --without-K #-}
-- The bounded monomials x^α (αᵢ < rᵢ·dᵢ) form an R-basis of R[x₀,…,x_{n−1}] / I,
-- I = (G₀(x₀)^r₀, …, G_{n−1}(x_{n−1})^r_{n−1}).
-- A polynomial bounded in every variable (`BoundAll`) is exactly an R-combination of bounded monomials
-- (its nested coefficient lists have lengths rᵢ·dᵢ), so the basis statement is:
--   `spanning`: every F is congruent modulo I to a bounded polynomial, namely reduceAll F;
--   `independent`: a bounded polynomial in I is 0;
--   `bounded-unique`: two bounded polynomials congruent modulo I are equal.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.Basis {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Polynomial.Multivariate R using (Multi; Poly)
open import Reduction.AllVariables R
open import Reduction.AllVariablesLaws R

private module N (n : ℕ) = CommutativeRing (Multi n)

-- F ∈ I with explicit quotients.
InIdeal : ∀ {n} → Vec Divisor n → Poly n → Set _
InIdeal {n} Ds F = Σ (Fin n → Poly n) λ Qs → N._≈_ n F (combo Ds Qs)

spanning : ∀ {n} (Ds : Vec Divisor n) F →
  BoundAll Ds (reduceAll Ds F) × Σ (Fin n → Poly n) λ Qs → N._≈_ n F (N._+_ n (combo Ds Qs) (reduceAll Ds F))
spanning Ds F = boundAll Ds F , quotients Ds F , idealAll Ds F

independent : ∀ {n} (Ds : Vec Divisor n) {B} → BoundAll Ds B → InIdeal Ds B → N._≈_ n B (N.0# n)
independent {n} Ds {B} b (Qs , e) =
  N.trans n (N.sym n (reduceAll-idem Ds b))
    (N.trans n (reduceAll-cong Ds e) (reduceAll-combo Ds Qs))

bounded-unique : ∀ {n} (Ds : Vec Divisor n) {B B′} → BoundAll Ds B → BoundAll Ds B′ →
  InIdeal Ds (N._-_ n B B′) → N._≈_ n B B′
bounded-unique {n} Ds {B} {B′} b b′ (Qs , e) =
  N.trans n (N.sym n (reduceAll-idem Ds b))
  (N.trans n (reduceAll-cong Ds (N.trans n (N.sym n (N.+-identityʳ n B))
     (N.trans n (N.+-cong n (N.refl n) (N.sym n (N.-‿inverseˡ n B′)))
     (N.trans n (N.sym n (N.+-assoc n B (N.-_ n B′) B′)) (N.+-cong n e (N.refl n))))))
  (N.trans n (reduceAll-+ Ds (combo Ds Qs) B′)
  (N.trans n (N.+-cong n (reduceAll-combo Ds Qs) (reduceAll-idem Ds b′)) (N.+-identityˡ n B′))))
