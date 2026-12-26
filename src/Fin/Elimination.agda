{-# OPTIONS --safe --without-K #-}

-- Dependent elimination of the indices Fin (m + n) and Fin (m * n) through
-- their introduction by blocks and by pairs: a property of every i ↑ˡ n and
-- m ↑ʳ j holds for every index of Fin (m + n), and a property of every
-- combine i j holds for every index of Fin (m * n).
-- The eliminators recurse on m, so they compute without transport.
module Fin.Elimination where

open import Level using (Level)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; combine)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)

private variable
  p : Level

+-elim : ∀ m {n} (P : Fin (m + n) → Set p) → (∀ i → P (i ↑ˡ n)) → (∀ j → P (m ↑ʳ j)) → ∀ k → P k
+-elim zero    P l r k       = r k
+-elim (suc m) P l r zero    = l zero
+-elim (suc m) P l r (suc k) = +-elim m (P ∘ suc) (l ∘ suc) r k

+-elim-↑ˡ : ∀ m {n} (P : Fin (m + n) → Set p) l r (i : Fin m) → +-elim m P l r (i ↑ˡ n) ≡ l i
+-elim-↑ˡ (suc m) P l r zero    = refl
+-elim-↑ˡ (suc m) P l r (suc i) = +-elim-↑ˡ m (P ∘ suc) (l ∘ suc) r i

+-elim-↑ʳ : ∀ m {n} (P : Fin (m + n) → Set p) l r (j : Fin n) → +-elim m P l r (m ↑ʳ j) ≡ r j
+-elim-↑ʳ zero    P l r j = refl
+-elim-↑ʳ (suc m) P l r j = +-elim-↑ʳ m (P ∘ suc) (l ∘ suc) r j

*-elim : ∀ m n (P : Fin (m * n) → Set p) → (∀ (i : Fin m) (j : Fin n) → P (combine i j)) → ∀ k → P k
*-elim (suc m) n P h = +-elim n P (h zero) (*-elim m n (P ∘ (n ↑ʳ_)) (h ∘ suc))

*-elim-combine : ∀ m n (P : Fin (m * n) → Set p) h (i : Fin m) (j : Fin n) → *-elim m n P h (combine i j) ≡ h i j
*-elim-combine (suc m) n P h zero    j = +-elim-↑ˡ n P (h zero) _ j
*-elim-combine (suc m) n P h (suc i) j =
  trans (+-elim-↑ʳ n P (h zero) _ (combine i j)) (*-elim-combine m n (P ∘ (n ↑ʳ_)) (h ∘ suc) i j)
