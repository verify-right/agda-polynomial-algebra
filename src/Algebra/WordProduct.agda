{-# OPTIONS --safe --without-K #-}
-- Sums distribute over products: Σ_w ∏ᵢ gᵢ(wᵢ) = ∏ᵢ Σ_a gᵢ(a), the sum running over all words w of length n.
--
-- L sums over the letters, S n over the words of length n (`Algebra.WordSum.IsWordSum`), and `term g w` is the
-- product ∏ᵢ gᵢ(wᵢ), given by its two computation rules. The only laws of L used are congruence and that it
-- commutes with multiplication by a constant on either side; multiplication need not commute.
--
-- This is the distributive law that composes polynomial functors, ΠΣ ≅ ΣΠ, read in a semiring.
-- Reference: N. Gambino, J. Kock, Polynomial functors and polynomial monads, https://arxiv.org/abs/0906.4931.
open import Algebra.Bundles using (Semiring)
module Algebra.WordProduct {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Algebra.WordSum using (IsWordSum; module Laws)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Functional using (foldr)
open import Function.Base using (_∘_)
open import Relation.Binary.Reasoning.Setoid setoid

∏ : ∀ {n} → (Fin n → Carrier) → Carrier
∏ = foldr _*_ 1#

module _ {a w} {A : Set a} {W : ℕ → Set w} {nil : W 0} {cons : ∀ {n} → A → W n → W (suc n)}
  {L : (A → Carrier) → Carrier} {S : ∀ n → (W n → Carrier) → Carrier}
  (s : IsWordSum setoid nil (λ {n} → cons {n}) (λ _ → L) S)
  (L-cong : ∀ {f g} → (∀ x → f x ≈ g x) → L f ≈ L g)
  (L-scaleˡ : ∀ c f → c * L f ≈ L (λ x → c * f x))
  (L-scaleʳ : ∀ c f → L f * c ≈ L (λ x → f x * c))
  where
  open IsWordSum s
  private module S = Laws setoid s (λ _ → L-cong)

  scaleˡ : ∀ n c f → c * S n f ≈ S n (λ v → c * f v)
  scaleˡ n c = S.image (c *_) *-congˡ (λ _ → L-scaleˡ c) n

  sum-product : (term : ∀ {n} → (Fin n → A → Carrier) → W n → Carrier) →
    (∀ g → term g nil ≈ 1#) →
    (∀ {n} (g : Fin (suc n) → A → Carrier) x v → term g (cons x v) ≈ g zero x * term (g ∘ suc) v) →
    ∀ n g → S n (term g) ≈ ∏ (λ i → L (g i))
  sum-product term t-nil t-cons zero    g = trans (at-nil _) (t-nil g)
  sum-product term t-nil t-cons (suc n) g = begin
    S (suc n) (term g)                             ≈⟨ at-cons n _ ⟩
    L (λ x → S n (λ v → term g (cons x v)))        ≈⟨ L-cong (λ x → S.cong n (t-cons g x)) ⟩
    L (λ x → S n (λ v → g zero x * term (g ∘ suc) v)) ≈⟨ L-cong (λ x → scaleˡ n (g zero x) _) ⟨
    L (λ x → g zero x * S n (term (g ∘ suc)))      ≈⟨ L-scaleʳ _ _ ⟨
    L (g zero) * S n (term (g ∘ suc))              ≈⟨ *-congˡ (sum-product term t-nil t-cons n (g ∘ suc)) ⟩
    ∏ (λ i → L (g i))                              ∎
