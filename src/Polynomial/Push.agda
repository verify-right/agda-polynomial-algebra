{-# OPTIONS --safe --cubical-compatible #-}
-- Shifting a vector by one place: push x (a₀, …, aₙ₋₁) = (x, a₀, …, aₙ₋₂).
-- Multiplication by X in a quotient of R[X] is push with the wrapped
-- top coefficient (Polynomial.Shift); in R[X]/(X^n) it is push 0.
module Polynomial.Push where

open import Level using (Level)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_)
import Relation.Binary.PropositionalEquality as E

private variable
  a : Level
  A : Set a

-- f applied k times.
iterate : (A → A) → ℕ → A → A
iterate f zero v = v
iterate f (suc k) v = f (iterate f k v)

push : ∀ {n} → A → Vec A n → Vec A n
push x [] = []
push x (a ∷ as) = x ∷ push a as

-- The last entry, or x for the empty vector.
final : ∀ {n} → A → Vec A n → A
final x [] = x
final x (a ∷ as) = final a as

push-snoc : ∀ {n} (x : A) (ys : Vec A n) y → push x (ys ∷ʳ y) E.≡ x ∷ ys
push-snoc x [] y = E.refl
push-snoc x (a ∷ ys) y = E.cong (x ∷_) (push-snoc a ys y)

final-snoc : ∀ {n} (x : A) (ys : Vec A n) y → final x (ys ∷ʳ y) E.≡ y
final-snoc x [] y = E.refl
final-snoc x (a ∷ ys) y = final-snoc a ys y
