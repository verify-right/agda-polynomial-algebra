{-# OPTIONS --safe --without-K #-}
-- Sums over `Fin n` and bounded sums over ℕ agree: for g : ℕ → R,
--   Σ_{i : Fin n} g (toℕ i) ≈ sumN n g.
-- The standard-library sum `sum` (used by `Matrix.Base._·_`) peels the first term; `sumN` peels the last. The bridge
-- is `sumN-head` (agda-polynomial-algebra, `Polynomial.BoundedSum`). It lets coefficient formulas stated with `sumN`
-- (for example `Polynomial.CauchyProduct.coeff-*`) be used for matrix products.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.FinSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; 0#; refl; sym; trans)
  renaming (+-cong to +ᴿ-cong)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as Fin
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring R) using (sum)
open import Polynomial.BoundedSum R using (sumN; sumN-head)

sum≈sumN : ∀ n (g : ℕ → Carrier) → sum {n} (λ i → g (toℕ i)) ≈ sumN n g
sum≈sumN zero g = refl
sum≈sumN (suc n) g = trans (+ᴿ-cong refl (sum≈sumN n (λ k → g (suc k)))) (sym (sumN-head n g))
