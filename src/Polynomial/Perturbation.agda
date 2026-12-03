{-# OPTIONS --safe --cubical-compatible #-}
-- The intertwining defect δ(a, b) = a·w - w·b of a fixed element w of an
-- (R,S)-bimodule. It is additive and satisfies the Leibniz rule
--   δ(a a′, b b′) ≈ a·δ(a′, b′) + δ(a, b)·b′.
-- Consequences: the telescoping formula for aᵏ·w - w·bᵏ and a Horner
-- recursion for p(a)·w - w·q(b). The rings need not be commutative.
open import Algebra.Bundles using (Ring; CommutativeMonoid)
open import Algebra.Module.Bundles using (Bimodule)
module Polynomial.Perturbation {r ℓr s ℓs m ℓm}
  {R : Ring r ℓr} {S : Ring s ℓs} (M : Bimodule R S m ℓm) where

open Bimodule M
import Polynomial.Vector
private
  module R = Ring R
  module S = Ring S
  module A = Polynomial.Vector R.semiring
  module B = Polynomial.Vector S.semiring
open import Data.Nat.Base using (ℕ; zero; suc; _∸_)
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Algebra.Definitions.RawMonoid +ᴹ-rawMonoid using (sum)
import Algebra.Properties.AbelianGroup +ᴹ-abelianGroup as G
import Algebra.Properties.CommutativeSemigroup (CommutativeMonoid.commutativeSemigroup +ᴹ-commutativeMonoid) as C
import Algebra.Module.Properties.LeftModule leftModule as L
import Algebra.Module.Properties.RightModule rightModule as Rt
open import Relation.Binary.Reasoning.Setoid ≈ᴹ-setoid

infixl 6 _-ᴹ_
_-ᴹ_ : Carrierᴹ → Carrierᴹ → Carrierᴹ
x -ᴹ y = x +ᴹ (-ᴹ y)

private
  diff-+ : ∀ x y u v → (x +ᴹ y) -ᴹ (u +ᴹ v) ≈ᴹ (x -ᴹ u) +ᴹ (y -ᴹ v)
  diff-+ x y u v = ≈ᴹ-trans (+ᴹ-congˡ (≈ᴹ-sym (G.⁻¹-∙-comm u v))) (C.interchange x y (-ᴹ u) (-ᴹ v))

  -- p - u ≈ (p - q) + (q - u).
  through : ∀ p q u → p -ᴹ u ≈ᴹ (p -ᴹ q) +ᴹ (q -ᴹ u)
  through p q u = ≈ᴹ-sym (begin
    (p -ᴹ q) +ᴹ (q -ᴹ u)       ≈⟨ +ᴹ-assoc p (-ᴹ q) (q -ᴹ u) ⟩
    p +ᴹ (-ᴹ q +ᴹ (q -ᴹ u))    ≈⟨ +ᴹ-congˡ (+ᴹ-assoc (-ᴹ q) q (-ᴹ u)) ⟨
    p +ᴹ ((-ᴹ q +ᴹ q) -ᴹ u)    ≈⟨ +ᴹ-congˡ (+ᴹ-congʳ (-ᴹ‿inverseˡ q)) ⟩
    p +ᴹ (0ᴹ -ᴹ u)             ≈⟨ +ᴹ-congˡ (+ᴹ-identityˡ (-ᴹ u)) ⟩
    p -ᴹ u                     ∎)

  *ₗ-diff : ∀ a x y → a *ₗ (x -ᴹ y) ≈ᴹ a *ₗ x -ᴹ a *ₗ y
  *ₗ-diff a x y = ≈ᴹ-trans (*ₗ-distribˡ a x (-ᴹ y)) (+ᴹ-congˡ (L.-ᴹ‿distrib-*ₗ a y))

  *ᵣ-diff : ∀ b x y → (x -ᴹ y) *ᵣ b ≈ᴹ x *ᵣ b -ᴹ y *ᵣ b
  *ᵣ-diff b x y = ≈ᴹ-trans (*ᵣ-distribʳ b x (-ᴹ y)) (+ᴹ-congˡ (Rt.-ᴹ‿distrib-*ᵣ y b))

  sum-cong : ∀ n {f g : Fin n → Carrierᴹ} → (∀ j → f j ≈ᴹ g j) → sum f ≈ᴹ sum g
  sum-cong zero h = ≈ᴹ-refl
  sum-cong (suc n) h = +ᴹ-cong (h F.zero) (sum-cong n (λ j → h (F.suc j)))

  *ₗ-sum : ∀ a n (f : Fin n → Carrierᴹ) → a *ₗ sum f ≈ᴹ sum (λ j → a *ₗ f j)
  *ₗ-sum a zero f = *ₗ-zeroʳ a
  *ₗ-sum a (suc n) f = ≈ᴹ-trans (*ₗ-distribˡ a _ _) (+ᴹ-congˡ (*ₗ-sum a n (λ j → f (F.suc j))))

-- The defect of w at (a, b).
module _ (w : Carrierᴹ) where

  δ : R.Carrier → S.Carrier → Carrierᴹ
  δ a b = a *ₗ w -ᴹ w *ᵣ b

  defect-+ : ∀ a a′ b b′ → δ (a R.+ a′) (b S.+ b′) ≈ᴹ δ a b +ᴹ δ a′ b′
  defect-+ a a′ b b′ = ≈ᴹ-trans
    (+ᴹ-cong (*ₗ-distribʳ w a a′) (-ᴹ‿cong (*ᵣ-distribˡ w b b′)))
    (diff-+ (a *ₗ w) (a′ *ₗ w) (w *ᵣ b) (w *ᵣ b′))

  -- Leibniz rule.
  defect-* : ∀ a a′ b b′ → δ (a R.* a′) (b S.* b′) ≈ᴹ a *ₗ δ a′ b′ +ᴹ δ a b *ᵣ b′
  defect-* a a′ b b′ = begin
    (a R.* a′) *ₗ w -ᴹ w *ᵣ (b S.* b′)
      ≈⟨ +ᴹ-cong (*ₗ-assoc a a′ w) (-ᴹ‿cong (≈ᴹ-sym (*ᵣ-assoc w b b′))) ⟩
    a *ₗ (a′ *ₗ w) -ᴹ (w *ᵣ b) *ᵣ b′
      ≈⟨ through _ (a *ₗ (w *ᵣ b′)) _ ⟩
    (a *ₗ (a′ *ₗ w) -ᴹ a *ₗ (w *ᵣ b′)) +ᴹ (a *ₗ (w *ᵣ b′) -ᴹ (w *ᵣ b) *ᵣ b′)
      ≈⟨ +ᴹ-cong (≈ᴹ-sym (*ₗ-diff a (a′ *ₗ w) (w *ᵣ b′)))
           (≈ᴹ-trans (+ᴹ-congʳ (≈ᴹ-sym (*ₗ-*ᵣ-assoc a w b′))) (≈ᴹ-sym (*ᵣ-diff b′ (a *ₗ w) (w *ᵣ b)))) ⟩
    a *ₗ δ a′ b′ +ᴹ δ a b *ᵣ b′
      ∎

  defect-zero : δ R.0# S.0# ≈ᴹ 0ᴹ
  defect-zero = ≈ᴹ-trans (+ᴹ-cong (*ₗ-zeroˡ w) (-ᴹ‿cong (*ᵣ-zeroʳ w)))
    (≈ᴹ-trans (+ᴹ-congˡ (G.ε⁻¹≈ε)) (+ᴹ-identityˡ 0ᴹ))

  defect-one : δ R.1# S.1# ≈ᴹ 0ᴹ
  defect-one = ≈ᴹ-trans (+ᴹ-cong (*ₗ-identityˡ w) (-ᴹ‿cong (*ᵣ-identityʳ w))) (-ᴹ‿inverseʳ w)

  -- One Horner step: p = x + a·p′ and q = y + b·q′.
  eval-defect : ∀ {n} x y (xs : Vec R.Carrier n) (ys : Vec S.Carrier n) a b →
    δ (A.eval (x ∷ xs) a) (B.eval (y ∷ ys) b) ≈ᴹ
      δ x y +ᴹ (a *ₗ δ (A.eval xs a) (B.eval ys b) +ᴹ δ a b *ᵣ B.eval ys b)
  eval-defect x y xs ys a b = ≈ᴹ-trans (defect-+ x _ y _) (+ᴹ-congˡ (defect-* a _ b _))

  -- aᵏ·w - w·bᵏ ≈ Σ_{j<k} aʲ·(a·w - w·b)·b^(k-1-j).
  pow-defect : ∀ a b k →
    δ (a A.^ k) (b B.^ k) ≈ᴹ sum (λ (j : Fin k) → (a A.^ toℕ j) *ₗ (δ a b *ᵣ (b B.^ (k ∸ suc (toℕ j)))))
  pow-defect a b zero = defect-one
  pow-defect a b (suc k) = begin
    δ (a A.^ suc k) (b B.^ suc k)
      ≈⟨ defect-* a (a A.^ k) b (b B.^ k) ⟩
    a *ₗ δ (a A.^ k) (b B.^ k) +ᴹ δ a b *ᵣ (b B.^ k)
      ≈⟨ +ᴹ-comm _ _ ⟩
    δ a b *ᵣ (b B.^ k) +ᴹ a *ₗ δ (a A.^ k) (b B.^ k)
      ≈⟨ +ᴹ-cong (≈ᴹ-sym (*ₗ-identityˡ _)) (≈ᴹ-trans (*ₗ-congˡ (pow-defect a b k)) (*ₗ-sum a k _)) ⟩
    R.1# *ₗ (δ a b *ᵣ (b B.^ k)) +ᴹ sum (λ (j : Fin k) → a *ₗ ((a A.^ toℕ j) *ₗ (δ a b *ᵣ (b B.^ (k ∸ suc (toℕ j))))))
      ≈⟨ +ᴹ-congˡ (sum-cong k λ j → ≈ᴹ-sym (*ₗ-assoc a _ _)) ⟩
    sum (λ (j : Fin (suc k)) → (a A.^ toℕ j) *ₗ (δ a b *ᵣ (b B.^ (suc k ∸ suc (toℕ j)))))
      ∎
