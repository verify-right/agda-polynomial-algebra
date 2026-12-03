{-# OPTIONS --safe --cubical-compatible #-}
-- Polynomial evaluation and intertwining maps.
-- An element w of an (R,S)-bisemimodule intertwines a ∈ R and b ∈ S when
-- a·w ≈ w·b. If the coefficients of p and q are intertwined pairwise, so are
-- p(a) and q(b). The rings need not be commutative and no subtraction is used.
open import Algebra.Bundles using (Semiring)
open import Algebra.Module.Bundles using (Bisemimodule)
module Polynomial.Intertwining {r ℓr s ℓs m ℓm}
  {R : Semiring r ℓr} {S : Semiring s ℓs} (M : Bisemimodule R S m ℓm) where

open Bisemimodule M
import Polynomial.Vector
private
  module R = Semiring R
  module S = Semiring S
  module A = Polynomial.Vector R
  module B = Polynomial.Vector S
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.Reasoning.Setoid ≈ᴹ-setoid

-- a·w ≈ w·b.
Intertwines : R.Carrier → Carrierᴹ → S.Carrier → Set ℓm
Intertwines a w b = a *ₗ w ≈ᴹ w *ᵣ b

-- The intertwined pairs contain 0 and 1 and are closed under + and ·.
zero-intertwines : ∀ w → Intertwines R.0# w S.0#
zero-intertwines w = ≈ᴹ-trans (*ₗ-zeroˡ w) (≈ᴹ-sym (*ᵣ-zeroʳ w))

one-intertwines : ∀ w → Intertwines R.1# w S.1#
one-intertwines w = ≈ᴹ-trans (*ₗ-identityˡ w) (≈ᴹ-sym (*ᵣ-identityʳ w))

+-intertwines : ∀ {a a′ w b b′} → Intertwines a w b → Intertwines a′ w b′ →
  Intertwines (a R.+ a′) w (b S.+ b′)
+-intertwines {a} {a′} {w} {b} {b′} h h′ = begin
  (a R.+ a′) *ₗ w        ≈⟨ *ₗ-distribʳ w a a′ ⟩
  a *ₗ w +ᴹ a′ *ₗ w      ≈⟨ +ᴹ-cong h h′ ⟩
  w *ᵣ b +ᴹ w *ᵣ b′      ≈⟨ *ᵣ-distribˡ w b b′ ⟨
  w *ᵣ (b S.+ b′)        ∎

*-intertwines : ∀ {a a′ w b b′} → Intertwines a w b → Intertwines a′ w b′ →
  Intertwines (a R.* a′) w (b S.* b′)
*-intertwines {a} {a′} {w} {b} {b′} h h′ = begin
  (a R.* a′) *ₗ w        ≈⟨ *ₗ-assoc a a′ w ⟩
  a *ₗ (a′ *ₗ w)         ≈⟨ *ₗ-congˡ h′ ⟩
  a *ₗ (w *ᵣ b′)         ≈⟨ *ₗ-*ᵣ-assoc a w b′ ⟨
  (a *ₗ w) *ᵣ b′         ≈⟨ *ᵣ-congʳ h ⟩
  (w *ᵣ b) *ᵣ b′         ≈⟨ *ᵣ-assoc w b b′ ⟩
  w *ᵣ (b S.* b′)        ∎

-- Coefficients intertwined pairwise.
Coefficients : ∀ {n} → Vec R.Carrier n → Carrierᴹ → Vec S.Carrier n → Set ℓm
Coefficients as w bs = ∀ i → Intertwines (lookup as i) w (lookup bs i)

-- Horner evaluation preserves intertwining.
eval-intertwines : ∀ {n} (as : Vec R.Carrier n) (bs : Vec S.Carrier n) {a w b} →
  Coefficients as w bs → Intertwines a w b → Intertwines (A.eval as a) w (B.eval bs b)
eval-intertwines [] [] {w = w} cs h = zero-intertwines w
eval-intertwines (x ∷ xs) (y ∷ ys) cs h =
  +-intertwines (cs F.zero) (*-intertwines h (eval-intertwines xs ys (λ i → cs (F.suc i)) h))

-- Powers: a·w ≈ w·b gives aᵏ·w ≈ w·bᵏ.
pow-intertwines : ∀ {a w b} k → Intertwines a w b → Intertwines (a A.^ k) w (b B.^ k)
pow-intertwines {w = w} zero h = one-intertwines w
pow-intertwines (suc k) h = *-intertwines h (pow-intertwines k h)
