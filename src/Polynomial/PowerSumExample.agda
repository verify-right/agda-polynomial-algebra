{-# OPTIONS --safe --without-K #-}
-- Power sums over 𝔽₅ = ℤ/5: S_m = Σ_{i<5} i^m = 0 for m ≤ 3, and S_4 = 4 = −1 ≠ 0 (so the bound m + 1 < p is sharp).
-- For f = 1 + 2X + 3X² (three coefficients, fewer than 5): f(0) = 1 and f(1)+f(2)+f(3)+f(4) = 1+2+4+2 = 4 = −f(0).
module Polynomial.PowerSumExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.List.Base using (List; _∷_; [])
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₅ : CommutativeRing _ _
𝔽₅ = ring (modular 4) (from-yes (laws? (modular 4)))

open CommutativeRing 𝔽₅ using (_+_; _*_; 0#; 1#)
open import Polynomial.BoundedSum 𝔽₅ using (sumN)
open import Polynomial.ListRing 𝔽₅ using (eval)

-- The enumeration ι i = i·1.
ι : ℕ → Fin 5
ι zero = 0#
ι (suc i) = ι i + 1#

unit : ∀ m → 0 ℕ.< m → m ℕ.< 5 → Σ (Fin 5) (λ y → ι m * y ≡ 1#)
unit 1 _ _ = 1F , refl
unit 2 _ _ = 3F , refl
unit 3 _ _ = 2F , refl
unit 4 _ _ = 4F , refl
unit (suc (suc (suc (suc (suc m))))) _ (s≤s (s≤s (s≤s (s≤s (s≤s ()))))) 

open import Polynomial.PowerSum 𝔽₅ 5 ι refl (λ _ → refl) refl unit

f : List (Fin 5)
f = 1F ∷ 2F ∷ 3F ∷ []

_ : S 0 ≡ 0F
_ = refl
_ : S 3 ≡ 0F
_ = refl
-- Sharpness: S₄ = Σ x⁴ = 4 ≠ 0 (Fermat: x⁴ = 1 for x ≠ 0).
_ : S 4 ≡ 4F
_ = refl

_ : sumN 5 (λ i → eval f (ι i)) ≡ 0F
_ = sum-eval f (s≤s (s≤s (s≤s (s≤s z≤n))))

-- The identity f(0) + Σ_{0<i<5} f(i) = 0 for the listed polynomial, by `value-at-0`.
_ : eval f (ι 0) + sumN (4) (λ i → eval f (ι (suc i))) ≡ 0F
_ = value-at-0 f (s≤s (s≤s (s≤s (s≤s z≤n))))
