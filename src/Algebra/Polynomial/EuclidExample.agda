{-# OPTIONS --safe --without-K #-}
-- Euclid's algorithm in 𝔽₇[X].
-- a = (X − 1)²(X − 2) and b = (X − 1)(X − 3) have g.c.d. X − 1 up to a
-- unit. The computed g is 2X + 5 = 2·(X − 1) (`gcd-value`), and the
-- returned Bézout coefficients satisfy g = s·a + t·b (`GCD.bezout`,
-- checked here by recomputation in `bezout-check`).
module Algebra.Polynomial.EuclidExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F)
open import Data.Fin.Properties using (_≟_; all?; any?)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing; _*_; 1#)

inverse : ∀ x → x ≢ 0F → ∃ λ y → x * y ≡ 1#
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl
inverse 2F _ = 4F , refl
inverse 3F _ = 5F , refl
inverse 4F _ = 2F , refl
inverse 5F _ = 3F , refl
inverse 6F _ = 6F , refl

open import Algebra.Polynomial.Base isCommutativeRing
open import Algebra.Polynomial.Degree isCommutativeRing _≟_ hiding (module Domain)
open import Algebra.Polynomial.Roots isCommutativeRing _≟_ using (lin; pow)
open import Algebra.Polynomial.Euclid isCommutativeRing _≟_ inverse

a b : Poly
a = pow (lin 1F) 2 *ₚ lin 2F
b = lin 1F *ₚ lin 3F

G = gcd a b

gcd-value : GCD.g G ≈ₚ 2F · lin 1F
gcd-value = from-yes (GCD.g G ≈? 2F · lin 1F)

bezout-check : GCD.g G ≈ₚ GCD.s G *ₚ a +ₚ GCD.t G *ₚ b
bezout-check = from-yes (GCD.g G ≈? GCD.s G *ₚ a +ₚ GCD.t G *ₚ b)
