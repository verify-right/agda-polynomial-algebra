{-# OPTIONS --safe --without-K #-}
-- Checks of the Graeffe step and the power-sum recursion.
module Polynomial.GraeffeExample where

open import Data.Nat.Base using (suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Bool.Base using (true; false)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

module Integers where
  open import Polynomial.ListRing +-*-commutativeRing using (Poly; _≈ₚ_; coeffs)
  open import Polynomial.PowerSumRecursion +-*-commutativeRing
  open import Polynomial.Graeffe +-*-commutativeRing

  -- (1 − T)(1 − 2T) and (1 − T)(1 − 4T).
  P Q : Poly
  P = + 1 ∷ -[1+ 2 ] ∷ + 2 ∷ []
  Q = + 1 ∷ -[1+ 4 ] ∷ + 4 ∷ []

  step : graeffe P ≈ₚ Q
  step = coeffs λ where
    0 → refl
    1 → refl
    2 → refl
    3 → refl
    4 → refl
    (suc (suc (suc (suc (suc n))))) → refl

  -- 1 + 2^n for n = 1, …, 4.
  sums : powerSum P 1 ≡ + 3 × powerSum P 2 ≡ + 5 × powerSum P 3 ≡ + 9 × powerSum P 4 ≡ + 17
  sums = refl , refl , refl , refl

  squaredSums : powerSum (graeffe P) 1 ≡ + 5 × powerSum (graeffe P) 2 ≡ + 17
  squaredSums = refl , refl

  -- Trailing zeros change neither the step nor the sums.
  padded : Poly
  padded = + 1 ∷ -[1+ 2 ] ∷ + 2 ∷ + 0 ∷ + 0 ∷ []

  paddedSums : powerSum padded 3 ≡ + 9 × powerSum (graeffe padded) 2 ≡ + 17
  paddedSums = refl , refl

-- Over 𝔽₂: xor is the sum, ∧ the product. No step divides by 2.
module CharacteristicTwo where
  open import Polynomial.ListRing xor-∧-commutativeRing using (Poly; _≈ₚ_; coeffs)
  open import Polynomial.PowerSumRecursion xor-∧-commutativeRing
  open import Polynomial.Graeffe xor-∧-commutativeRing

  -- 1 + T + T², with roots of order 3: squaring permutes them.
  P : Poly
  P = true ∷ true ∷ true ∷ []

  fixed : graeffe P ≈ₚ P
  fixed = coeffs λ where
    0 → refl
    1 → refl
    2 → refl
    3 → refl
    4 → refl
    (suc (suc (suc (suc (suc n))))) → refl

  sums : powerSum P 1 ≡ true × powerSum P 2 ≡ true × powerSum P 3 ≡ false × powerSum P 4 ≡ true
  sums = refl , refl , refl , refl
