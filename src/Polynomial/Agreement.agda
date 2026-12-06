{-# OPTIONS --safe --cubical-compatible #-}
-- Distinct low-degree polynomials have few common evaluations.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
module Polynomial.Agreement {c ℓ} (R : CommutativeRing c ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R)) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong; subst)
open import Polynomial.DenseLaws R
open import Polynomial.Roots R using (Zero; Distinct)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
import Polynomial.Roots R as Roots

-- The root-bound list is constructed using decidable equality of values.
agrees : ∀ {d} → Poly d → Poly d → Carrier → Bool
agrees p q x = does (eval p x ≈? eval q x)

count : ∀ {d} → Poly d → Poly d → List Carrier → ℕ
count p q [] = zero
count p q (x ∷ xs) with agrees p q x
... | true = suc (count p q xs)
... | false = count p q xs

private
  selected : ∀ {d} → Poly d → Poly d → List Carrier → List Carrier
  selected p q [] = []
  selected p q (x ∷ xs) with agrees p q x
  ... | true = x ∷ selected p q xs
  ... | false = selected p q xs

  count-length : ∀ {d} (p q : Poly d) xs → count p q xs ≡ length (selected p q xs)
  count-length p q [] = E.refl
  count-length p q (x ∷ xs) with agrees p q x
  ... | true = cong suc (count-length p q xs)
  ... | false = count-length p q xs

  selected-fresh : ∀ {d} (p q : Poly d) {x} xs →
    All (λ y → x ≈ y → ⊥) xs → All (λ y → x ≈ y → ⊥) (selected p q xs)
  selected-fresh p q [] [] = []
  selected-fresh p q (x ∷ xs) (fresh ∷ rest) with agrees p q x
  ... | true = fresh ∷ selected-fresh p q xs rest
  ... | false = selected-fresh p q xs rest

  selected-distinct : ∀ {d} (p q : Poly d) xs → Distinct xs → Distinct (selected p q xs)
  selected-distinct p q [] [] = []
  selected-distinct p q (x ∷ xs) (fresh ∷ rest) with agrees p q x
  ... | true = selected-fresh p q xs fresh ∷ selected-distinct p q xs rest
  ... | false = selected-distinct p q xs rest

  sound : ∀ {d} (p q : Poly d) x → agrees p q x ≡ true → eval p x ≈ eval q x
  sound p q x eq with eval p x ≈? eval q x
  ... | yes h = h
  ... | no _ with () ← eq

  diff-root : ∀ {d} (p q : Poly d) x → eval p x ≈ eval q x → eval (addP p (negP q)) x ≈ 0#
  diff-root p q x eq = trans (add-eval p (negP q) x)
    (trans (+-cong eq (neg-eval q x)) (-‿inverseʳ (eval q x)))

  selected-roots : ∀ {d} (p q : Poly d) xs → All (λ x → eval (addP p (negP q)) x ≈ 0#) (selected p q xs)
  selected-roots p q [] = []
  selected-roots p q (x ∷ xs) with agrees p q x in eq
  ... | true = diff-root p q x (sound p q x eq) ∷ selected-roots p q xs
  ... | false = selected-roots p q xs

-- Zero difference entails coefficientwise setoid equality, not necessarily
-- propositional equality of the coefficient representations.
zero-difference-coefficients : ∀ {d} (p q : Poly d) → Zero (addP p (negP q)) → Pointwise _≈_ (toVec p) (toVec q)
zero-difference-coefficients (con a) (con b) h = subtract-zero a b h ∷ []
zero-difference-coefficients (a ▹ p) (b ▹ q) (h , rest) =
  subtract-zero a b h ∷ zero-difference-coefficients p q rest

coefficient-apart-nonzero : ∀ {d} (p q : Poly d) →
  (Pointwise _≈_ (toVec p) (toVec q) → ⊥) → Zero (addP p (negP q)) → ⊥
coefficient-apart-nonzero p q apart h = apart (zero-difference-coefficients p q h)

-- Explicit nonzero difference avoids identifying propositional and
-- coefficientwise equality in a setoid-valued polynomial representation.
agreement-bound : ∀ (no-zero-divisors : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#)
  {d} (p q : Poly d) → (Zero (addP p (negP q)) → ⊥) →
  (xs : List Carrier) → Distinct xs → count p q xs ≤ d
agreement-bound no-zero-divisors p q nonzero xs distinct =
  subst (_≤ _) (E.sym (count-length p q xs))
    (Roots.IntegralDomain.roots-bound no-zero-divisors (addP p (negP q)) nonzero
      (selected p q xs) (selected-distinct p q xs distinct) (selected-roots p q xs))
