{-# OPTIONS --safe --cubical-compatible #-}
-- Multilinear extensions of tables on the Boolean cube.
--
-- A table w : {0,1}^ℓ → R has the multilinear extension
--   MLE(w)(r₁, …, r_ℓ) = (1 − r₁)·MLE(w(0, ·))(r₂, …) + r₁·MLE(w(1, ·))(r₂, …)
-- (`mle`), and the Boolean basis polynomial
--   χ_b(r) = Πᵢ (if bᵢ then rᵢ else 1 − rᵢ)                       (`χ`).
--   * `mle-vertex`: MLE(w)(b) = w(b) at Boolean points;
--   * `mle-+`, `mle-scale`, `mle-zero`, `mle-cong`: MLE(w)(r) is R-linear
--     in the table w;
--   * `mle-indicator`: the table that is c at b and 0 elsewhere has
--     MLE c·χ_b(r).
--   * `χ-ones`, `χ-flip`: at the all-ones vertex χ(r) = Πᵢ rᵢ, and
--     flipping coordinate i multiplies it by (uᵢ − 1) when rᵢuᵢ = 1
--     (the star placement of SmallWood+, ePrint 2026/2880, Lemma 2).
-- Together these give MLE(w)(r) = Σ_b χ_b(r)·w(b) for finitely many
-- nonzero entries. Any commutative ring suffices.
-- Reference: Thaler, *Proofs, Arguments, and Zero-Knowledge*, §3.5
-- (Lemma 3.8, multilinear extensions and the basis χ_w),
-- https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Multilinear {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:+_; _:*_; _:=_)
import Algebra.Properties.Ring ring as RingP
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mul

-- A table on the Boolean cube.
Table : ℕ → Set c
Table n = Vec Bool n → Carrier

mle : ∀ {n} → Table n → Vec Carrier n → Carrier
mle {zero} w [] = w []
mle {suc n} w (r ∷ rs) = (1# - r) * mle (λ b → w (false ∷ b)) rs + r * mle (λ b → w (true ∷ b)) rs

χ : ∀ {n} → Vec Bool n → Vec Carrier n → Carrier
χ [] [] = 1#
χ (false ∷ b) (r ∷ rs) = (1# - r) * χ b rs
χ (true ∷ b) (r ∷ rs) = r * χ b rs

-- Boolean points as field elements.
embed : ∀ {n} → Vec Bool n → Vec Carrier n
embed = map (λ b → if b then 1# else 0#)

-- The table that is c at b and 0 elsewhere.
indicator : ∀ {n} → Vec Bool n → Carrier → Table n
indicator [] a [] = a
indicator (false ∷ b) a (false ∷ y) = indicator b a y
indicator (false ∷ b) a (true ∷ y) = 0#
indicator (true ∷ b) a (false ∷ y) = 0#
indicator (true ∷ b) a (true ∷ y) = indicator b a y

-- A relation that is preserved by every interpolation (1 - r) x + r y is
-- preserved by mle.
mle-preserves : ∀ {ℓ′} (_~_ : Carrier → Carrier → Set ℓ′) →
  (∀ r {x x′ y y′} → x ~ x′ → y ~ y′ → ((1# - r) * x + r * y) ~ ((1# - r) * x′ + r * y′)) →
  ∀ {n} {w w′ : Table n} → (∀ b → w b ~ w′ b) → ∀ rs → mle w rs ~ mle w′ rs
mle-preserves _~_ step e [] = e []
mle-preserves _~_ step e (r ∷ rs) =
  step r (mle-preserves _~_ step (λ b → e (false ∷ b)) rs) (mle-preserves _~_ step (λ b → e (true ∷ b)) rs)

mle-cong : ∀ {n} {w w′ : Table n} → (∀ b → w b ≈ w′ b) → ∀ rs → mle w rs ≈ mle w′ rs
mle-cong = mle-preserves _≈_ (λ r p q → +-cong (*-congˡ p) (*-congˡ q))

mle-+ : ∀ {n} (w w′ : Table n) rs → mle (λ b → w b + w′ b) rs ≈ mle w rs + mle w′ rs
mle-+ w w′ [] = refl
mle-+ w w′ (r ∷ rs) = begin
  (1# - r) * mle (λ b → w (false ∷ b) + w′ (false ∷ b)) rs + r * mle (λ b → w (true ∷ b) + w′ (true ∷ b)) rs
    ≈⟨ +-cong (*-cong refl (mle-+ _ _ rs)) (*-cong refl (mle-+ _ _ rs)) ⟩
  (1# - r) * (u₀ + v₀) + r * (u₁ + v₁)
    ≈⟨ solve 6 (λ s r u₀ v₀ u₁ v₁ → s :* (u₀ :+ v₀) :+ r :* (u₁ :+ v₁) :=
                 (s :* u₀ :+ r :* u₁) :+ (s :* v₀ :+ r :* v₁)) refl (1# - r) r u₀ v₀ u₁ v₁ ⟩
  ((1# - r) * u₀ + r * u₁) + ((1# - r) * v₀ + r * v₁) ∎
  where
  u₀ = mle (λ b → w (false ∷ b)) rs
  u₁ = mle (λ b → w (true ∷ b)) rs
  v₀ = mle (λ b → w′ (false ∷ b)) rs
  v₁ = mle (λ b → w′ (true ∷ b)) rs

mle-scale : ∀ {n} a (w : Table n) rs → mle (λ b → a * w b) rs ≈ a * mle w rs
mle-scale a w = mle-preserves (λ u v → u ≈ a * v)
  (λ r {_} {x} {_} {y} p q → trans (+-cong (*-congˡ p) (*-congˡ q))
    (solve 5 (λ s r a x y → s :* (a :* x) :+ r :* (a :* y) := a :* (s :* x :+ r :* y)) refl (1# - r) r a x y))
  (λ _ → refl)

mle-zero : ∀ {n} (rs : Vec Carrier n) → mle (λ _ → 0#) rs ≈ 0#
mle-zero rs = trans (mle-cong (λ _ → sym (zeroˡ 0#)) rs) (trans (mle-scale 0# (λ _ → 0#) rs) (zeroˡ _))

private
  one-minus-one : 1# - 1# ≈ 0#
  one-minus-one = -‿inverseʳ 1#

  one-minus-zero : 1# - 0# ≈ 1#
  one-minus-zero = trans (+-cong refl RingP.-0#≈0#) (+-identityʳ 1#)

  -- s·0 + t·y ≈ t·y and s·x + t·0 ≈ s·x.
  drop-left : ∀ s t y → s * 0# + t * y ≈ t * y
  drop-left s t y = trans (+-cong (zeroʳ s) refl) (+-identityˡ _)

  drop-right : ∀ s t x → s * x + t * 0# ≈ s * x
  drop-right s t x = trans (+-cong refl (zeroʳ t)) (+-identityʳ _)

-- MLE(w) agrees with w on the Boolean cube.
mle-vertex : ∀ {n} (w : Table n) b → mle w (embed b) ≈ w b
mle-vertex w [] = refl
mle-vertex w (false ∷ b) = begin
  (1# - 0#) * mle (λ y → w (false ∷ y)) (embed b) + 0# * mle (λ y → w (true ∷ y)) (embed b)
    ≈⟨ +-cong (*-cong one-minus-zero (mle-vertex _ b)) (zeroˡ _) ⟩
  1# * w (false ∷ b) + 0#  ≈⟨ trans (+-identityʳ _) (*-identityˡ _) ⟩
  w (false ∷ b) ∎
mle-vertex w (true ∷ b) = begin
  (1# - 1#) * mle (λ y → w (false ∷ y)) (embed b) + 1# * mle (λ y → w (true ∷ y)) (embed b)
    ≈⟨ +-cong (trans (*-cong one-minus-one refl) (zeroˡ _)) (*-cong refl (mle-vertex _ b)) ⟩
  0# + 1# * w (true ∷ b)  ≈⟨ trans (+-identityˡ _) (*-identityˡ _) ⟩
  w (true ∷ b) ∎

-- The indicator table of b with value a has MLE a·χ_b.
mle-indicator : ∀ {n} (b : Vec Bool n) a rs → mle (indicator b a) rs ≈ a * χ b rs
mle-indicator [] a [] = sym (*-identityʳ a)
mle-indicator (false ∷ b) a (r ∷ rs) = begin
  (1# - r) * mle (indicator b a) rs + r * mle (λ _ → 0#) rs
    ≈⟨ +-cong (*-cong refl (mle-indicator b a rs)) (*-cong refl (mle-zero rs)) ⟩
  (1# - r) * (a * χ b rs) + r * 0#  ≈⟨ drop-right _ r _ ⟩
  (1# - r) * (a * χ b rs)           ≈⟨ Mul.x∙yz≈y∙xz (1# - r) a (χ b rs) ⟩
  a * ((1# - r) * χ b rs) ∎
mle-indicator (true ∷ b) a (r ∷ rs) = begin
  (1# - r) * mle (λ _ → 0#) rs + r * mle (indicator b a) rs
    ≈⟨ +-cong (*-cong refl (mle-zero rs)) (*-cong refl (mle-indicator b a rs)) ⟩
  (1# - r) * 0# + r * (a * χ b rs)  ≈⟨ drop-left (1# - r) r _ ⟩
  r * (a * χ b rs)                  ≈⟨ Mul.x∙yz≈y∙xz r a (χ b rs) ⟩
  a * (r * χ b rs) ∎

-- The all-ones vertex and its single-coordinate flips (a star).
ones : ∀ {n} → Vec Bool n
ones {zero} = []
ones {suc n} = true ∷ ones

flip : ∀ {n} → Fin n → Vec Bool n
flip {suc n} Fin.zero = false ∷ ones
flip {suc n} (Fin.suc i) = true ∷ flip i

product : ∀ {n} → Vec Carrier n → Carrier
product [] = 1#
product (r ∷ rs) = r * product rs

-- χ_ones(r) = Πᵢ rᵢ.
χ-ones : ∀ {n} (rs : Vec Carrier n) → χ ones rs ≈ product rs
χ-ones [] = refl
χ-ones (r ∷ rs) = *-cong refl (χ-ones rs)

-- If rᵢuᵢ = 1, then χ_{flip i}(r) = χ_ones(r)·(uᵢ − 1).
χ-flip : ∀ {n} (i : Fin n) (rs : Vec Carrier n) u → lookup rs i * u ≈ 1# →
  χ (flip i) rs ≈ χ ones rs * (u - 1#)
χ-flip Fin.zero (r ∷ rs) u ru = begin
  (1# - r) * χ ones rs                ≈⟨ *-cong (sym step) refl ⟩
  (r * (u - 1#)) * χ ones rs          ≈⟨ Mul.xy∙z≈xz∙y r (u - 1#) (χ ones rs) ⟩
  (r * χ ones rs) * (u - 1#) ∎
  where
  -- r(u − 1) = ru − r = 1 − r.
  step : r * (u - 1#) ≈ 1# - r
  step = trans (distribˡ r u (- 1#)) (+-cong ru (trans (sym (RingP.-‿distribʳ-* r 1#)) (-‿cong (*-identityʳ r))))
χ-flip (Fin.suc i) (r ∷ rs) u ru = trans (*-cong refl (χ-flip i rs u ru)) (sym (*-assoc r (χ ones rs) (u - 1#)))
