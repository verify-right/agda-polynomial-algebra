{-# OPTIONS --safe --cubical-compatible #-}
-- Bounded quotient and remainder for a fixed-size monic divisor.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MonicShortDivision {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier)
open import Data.Nat.Base using (zero; suc; _+_)
open import Data.Vec.Base using (Vec; []; _∷_; head; tail)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
import Polynomial.Monic R as M

-- A dividend with n+p coefficients has a quotient of length n and a
-- remainder of length p. The p-coefficient base case needs no divisions.
divide : ∀ {p n} → Vec Carrier p → Vec Carrier (n + p) → Vec Carrier n × Vec Carrier p
divide {n = zero} g w = [] , w
divide {n = suc n} g (a ∷ as) with divide {n = n} g as
... | q , r = M.top (a ∷ r) ∷ q , M.step g (a ∷ r)

quotient : ∀ {p n} → Vec Carrier p → Vec Carrier (n + p) → Vec Carrier n
quotient {n = n} g w = proj₁ (divide {n = n} g w)

remainder : ∀ {p n} → Vec Carrier p → Vec Carrier (n + p) → Vec Carrier p
remainder {n = n} g w = proj₂ (divide {n = n} g w)

-- The output reconstructs the original dividend coefficientwise.
reconstruct : ∀ {p n} (g : Vec Carrier p) (w : Vec Carrier (n + p)) →
  M._≋_ (M.compose g (quotient {n = n} g w) (remainder {n = n} g w)) w
reconstruct {n = zero} g w = M.≋-refl
reconstruct {n = suc n} g (a ∷ as) with divide {n = n} g as | reconstruct {n = n} g as
... | q , r | ih = M.headᵖ restored ∷ M.≋-trans (M.compose-cong g M.≋-refl (M.tailᵖ restored)) ih
  where restored = M.undo-step g (a ∷ r)

-- If the dividend is a known product, monic uniqueness recovers its
-- quotient and proves that its remainder is zero.
recover : ∀ {p n} (g : Vec Carrier p) (w : Vec Carrier (n + p)) (q : Vec Carrier n) →
  M._≋_ (M.compose g q (M.zeros p)) w →
  M._≋_ (quotient {n = n} g w) q × M._≋_ (remainder {n = n} g w) (M.zeros p)
recover {p} {n} g w q product = M.unique g _ q _ (M.zeros p)
  (M.≋-trans (reconstruct {n = n} g w) (M.≋-sym product))
