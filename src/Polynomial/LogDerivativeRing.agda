{-# OPTIONS --safe --without-K #-}
-- Logarithmic derivatives for a derivation D of a commutative ring S.
--
-- `LogD s a` says D s ≈ s·a, that is, a = D s / s when s is invertible. It is stated without division.
--   `logD-one`, `logD-*`: LogD takes products to sums;
--   `logD-geometric`: if s ≈ 1 + x·s (s = 1/(1 − x)) and D x ≈ k·x, then D s / s = k·x·s.
-- Reference: N. Bourbaki, Algebra II, Chapter IV, §4 (derivations of formal power series and the logarithmic
-- derivative).
open import Algebra.Bundles using (CommutativeRing)

module Polynomial.LogDerivativeRing {a ℓ} (S : CommutativeRing a ℓ) where

import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open CommutativeRing S renaming (Carrier to A; _≈_ to _≋_; _+_ to _⊕_; _*_ to _⊗_; -_ to ⊖_; 0# to O; 1# to I)

module Derivation
  (D : A → A)
  (D-cong : ∀ {x y} → x ≋ y → D x ≋ D y)
  (D-+ : ∀ x y → D (x ⊕ y) ≋ D x ⊕ D y)
  (D-* : ∀ x y → D (x ⊗ y) ≋ D x ⊗ y ⊕ x ⊗ D y)
  (D-1 : D I ≋ O)
  where

  open import Algebra.Properties.CommutativeSemigroup (*-commutativeSemigroup)
    using (xy∙z≈y∙xz; x∙yz≈xy∙z)
  open import Algebra.Properties.Ring ring using () renaming (-‿distribˡ-* to neg-*)
  open import Algebra.Properties.Group +-group using () renaming (x≈z//y to move)
  private module E = SetoidReasoning (setoid)

  -- a = D s / s.
  LogD : A → A → Set ℓ
  LogD s a = D s ≋ s ⊗ a

  logD-cong : ∀ {s t a b} → s ≋ t → a ≋ b → LogD s a → LogD t b
  logD-cong e f l = trans (sym (D-cong e))
    (trans l (*-cong e f))

  logD-one : LogD I O
  logD-one = trans D-1 (sym (zeroʳ I))

  logD-* : ∀ {s t a b} → LogD s a → LogD t b → LogD (s ⊗ t) (a ⊕ b)
  logD-* {s} {t} {a} {b} ls lt = E.begin
    D (s ⊗ t)                    E.≈⟨ D-* s t ⟩
    D s ⊗ t ⊕ s ⊗ D t            E.≈⟨ +-cong (*-congʳ ls) (*-congˡ lt) ⟩
    (s ⊗ a) ⊗ t ⊕ s ⊗ (t ⊗ b)    E.≈⟨ +-cong (trans (*-assoc s a t) (trans (*-congˡ (*-comm a t)) (sym (*-assoc s t a))))
                                          (x∙yz≈xy∙z s t b) ⟩
    (s ⊗ t) ⊗ a ⊕ (s ⊗ t) ⊗ b    E.≈⟨ sym (distribˡ (s ⊗ t) a b) ⟩
    (s ⊗ t) ⊗ (a ⊕ b)            E.∎

  -- s = 1/(1 − x) with D x = k·x has D s / s = k·x·s.
  logD-geometric : ∀ {s x k} → s ≋ I ⊕ x ⊗ s → D x ≋ k ⊗ x → LogD s (k ⊗ (x ⊗ s))
  logD-geometric {s} {x} {k} fixed dx = E.begin
    D s                        E.≈⟨ sym (*-identityˡ (D s)) ⟩
    I ⊗ D s                    E.≈⟨ *-congʳ (sym inverse) ⟩
    (s ⊗ (I ⊕ ⊖ x)) ⊗ D s      E.≈⟨ *-assoc s (I ⊕ ⊖ x) (D s) ⟩
    s ⊗ ((I ⊕ ⊖ x) ⊗ D s)      E.≈⟨ *-congˡ key ⟩
    s ⊗ (k ⊗ (x ⊗ s))          E.∎
    where
    one-minus : ∀ y → (I ⊕ ⊖ x) ⊗ y ≋ y ⊕ ⊖ (x ⊗ y)
    one-minus y = trans (distribʳ y I (⊖ x)) (+-cong (*-identityˡ y) (sym (neg-* x y)))

    inverse : s ⊗ (I ⊕ ⊖ x) ≋ I
    inverse = trans (*-comm s _) (trans (one-minus s) (trans (+-congʳ fixed)
      (trans (+-assoc I (x ⊗ s) _) (trans (+-congˡ (-‿inverseʳ (x ⊗ s))) (+-identityʳ I)))))

    derivative : D s ≋ k ⊗ (x ⊗ s) ⊕ x ⊗ D s
    derivative = trans (D-cong fixed) (trans (D-+ I (x ⊗ s)) (trans (+-cong D-1 (D-* x s))
      (trans (+-identityˡ _) (+-congʳ (trans (*-congʳ dx) (*-assoc k x s))))))

    key : (I ⊕ ⊖ x) ⊗ D s ≋ k ⊗ (x ⊗ s)
    key = trans (one-minus (D s)) (sym (move (k ⊗ (x ⊗ s)) (x ⊗ D s) (D s) (sym derivative)))
