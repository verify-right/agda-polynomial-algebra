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

------------------------------------------------------------------------
-- Sums over Fin (m * n) are nested sums over Fin m and Fin n.

open CommutativeRing R using (+-identityˡ; +-assoc)
open import Data.Fin.Base using (inject+; raise; combine)

-- sum over Fin (n + k) splits into the first n and the last k indices
sum-split : ∀ n k (f : Fin (n ℕ.+ k) → Carrier) →
            sum f ≈ sum (λ i → f (inject+ k i)) + sum (λ j → f (raise n j))
sum-split zero k f = sym (+-identityˡ _)
sum-split (suc n) k f = trans (+ᴿ-cong refl (sum-split n k (λ i → f (Fin.suc i)))) (sym (+-assoc _ _ _))

sum-nested : ∀ m n (f : Fin (m ℕ.* n) → Carrier) →
             sum f ≈ sum {m} (λ i → sum {n} (λ a → f (combine i a)))
sum-nested zero n f = refl
sum-nested (suc m) n f = trans (sum-split n (m ℕ.* n) f) (+ᴿ-cong refl (sum-nested m n (λ j → f (raise n j))))
