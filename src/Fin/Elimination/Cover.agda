{-# OPTIONS --safe --without-K #-}

-- The eliminators of Fin (m + n) and Fin (m * n) satisfy their computation
-- rules, so uniqueness and fusion hold: a function on Fin (m * n) is determined
-- by its values at combine i j.
module Fin.Elimination.Cover where

open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; combine)
open import Data.Nat.Base using (_*_)
open import Data.Product.Base using (_×_; _,_; uncurry)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Function.Base using (_∘_)
open import Fin.Elimination
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Shape.Elimination using (IsCover; cover-ext)

block-cover : ∀ m n {ℓ} → IsCover {C = Fin m ⊎ Fin n} [ _↑ˡ n , m ↑ʳ_ ] ℓ
block-cover m n = record
  { elim       = λ P h → +-elim m P (h ∘ inj₁) (h ∘ inj₂)
  ; elim-intro = λ { P h (inj₁ i) → +-elim-↑ˡ m P _ _ i ; P h (inj₂ j) → +-elim-↑ʳ m P (h ∘ inj₁) _ j } }

pair-cover : ∀ m n {ℓ} → IsCover {C = Fin m × Fin n} (uncurry combine) ℓ
pair-cover m n = record
  { elim       = λ P h → *-elim m n P (λ i j → h (i , j))
  ; elim-intro = λ { P h (i , j) → *-elim-combine m n P _ i j } }

combine-ext : ∀ m n {a} {A : Set a} (f g : Fin (m * n) → A) → (∀ i j → f (combine i j) ≡ g (combine i j)) → ∀ k → f k ≡ g k
combine-ext m n f g e = cover-ext (pair-cover m n) f g (λ (i , j) → e i j)
