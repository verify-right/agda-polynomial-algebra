{-# OPTIONS --safe --without-K #-}
-- Bézout coefficients over ℤ/4: X and X − 1 (difference 1) and X and X − 3
-- (difference 3, with 3·3 = 1) are coprime although ℤ/4 is not a field;
-- X and X − 2 are not (2 is not a unit), and indeed 2X(X − 2) = 0.
module Algebra.Polynomial.CoprimeExample where

open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Ring.FiniteTable

ℤ4 : CommutativeRing _ _
ℤ4 = ring (modular 3) (from-yes (laws? (modular 3)))

open CommutativeRing ℤ4 using (isCommutativeRing)
open import Algebra.Polynomial.Coprime isCommutativeRing

x-and-x-1 : Cop (lin 0F) (lin 1F)
x-and-x-1 = lin-cop 0F 1F 1F refl

x-and-x-3 : Cop (lin 0F) (lin 3F)
x-and-x-3 = lin-cop 0F 3F 3F refl

x²-and-x-1³ : Cop (pow (lin 0F) 2) (pow (lin 1F) 3)
x²-and-x-1³ = pow-cop 0F 1F 1F refl 2 3

-- Multiplicities: f = 2X² + 2X over ℤ/4 is divisible by X and by X − 1
-- (the nodes 0, 1 are unit-separated), so 1 + 1 ≤ deg f = 2.
open import Algebra.Polynomial.Base isCommutativeRing using (Poly; coeffs; _∣_; divides; _≈ₚ_)
open import Algebra.Polynomial.MultiplicityBound isCommutativeRing _≟_ (λ ()) using (multiplicity-bound; total)
open import Algebra.Polynomial.Degree isCommutativeRing _≟_ using (Degree; degree-at)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Nat.Base using (ℕ; suc; zero; _≤_; s≤s; z≤n)


f : Poly
f = 0F ∷ 2F ∷ 2F ∷ []

Df : Degree f 2
Df = degree-at (λ ()) λ { zero () ; (suc zero) (s≤s ()) ; (suc (suc zero)) (s≤s (s≤s ())) ; (suc (suc (suc n))) _ → refl }

x∣f : pow (lin 0F) 1 ∣ f
x∣f = divides (2F ∷ 2F ∷ []) (coeffs λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl ; (suc (suc (suc n))) → refl })

x-1∣f : pow (lin 1F) 1 ∣ f
x-1∣f = divides (0F ∷ 2F ∷ []) (coeffs λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl ; (suc (suc (suc n))) → refl })

roots : Roots
roots = (0F , 1) ∷ (1F , 1) ∷ []

bound : total roots ≤ 2
bound = multiplicity-bound roots Df (((1F , refl) ∷ []) ∷ [] ∷ []) (x∣f ∷ x-1∣f ∷ [])
