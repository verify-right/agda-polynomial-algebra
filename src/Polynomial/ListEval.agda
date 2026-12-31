{-# OPTIONS --safe --without-K #-}
-- Evaluation of a polynomial R[X] in a commutative ring S at a point x ∈ S, along a ring homomorphism φ : R → S:
--     evalφ (a₀ + a₁X + …) x = φ a₀ + φ a₁ x + …                         (Horner's rule).
-- `evalφ` respects `_≈ₚ_` and is a ring homomorphism R[X] → S for each x (`evalφ-+`, `evalφ-*`, `evalφ-1`), with
-- `evalφ (const a) x = φ a`, `evalφ X x = x`. This is the universal property of R[X] used for substitution
-- (`Polynomial.Multivariate`); it is the instance of `Polynomial.ListRing.Substitution` at S. Reference: S. Lang, Algebra, rev. 3rd ed., Chapter IV, Prop. 1.1.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Polynomial.ListEval {c ℓ c′ ℓ′} (R : CommutativeRing c ℓ) (S : CommutativeRing c′ ℓ′)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) φ) where

open import Data.List.Base using (List; []; _∷_)
import Polynomial.ListRing R as P
open P using (Poly; _≈ₚ_; _+ₚ_; _*ₚ_; _·_; const; X)
open CommutativeRing S using (Carrier; _≈_; _+_; _*_; 0#; 1#; refl; trans)
module H = IsRingHomomorphism hom

evalφ : Poly → Carrier → Carrier
evalφ [] x = 0#
evalφ (a ∷ p) x = φ a + x * evalφ p x

private
  module Evaluation x = P.Substitution (CommutativeRing.semiring S) H.isSemiringHomomorphism
    x (λ a → CommutativeRing.*-comm S (φ a) x) {h = λ p → evalφ p x} (record { on-[] = refl ; on-∷ = λ a p → refl })

evalφ-zero : ∀ {p} x → p ≈ₚ [] → evalφ p x ≈ 0#
evalφ-zero x = Evaluation.vanishes x

evalφ-cong : ∀ {p q} x → p ≈ₚ q → evalφ p x ≈ evalφ q x
evalφ-cong x = Evaluation.cong x

evalφ-+ : ∀ p q x → evalφ (p +ₚ q) x ≈ evalφ p x + evalφ q x
evalφ-+ p q x = Evaluation.+-homo x p q

evalφ-· : ∀ a p x → evalφ (a · p) x ≈ φ a * evalφ p x
evalφ-· a p x = Evaluation.·-homo x a p

evalφ-* : ∀ p q x → evalφ (p *ₚ q) x ≈ evalφ p x * evalφ q x
evalφ-* p q x = Evaluation.*-homo x p q

evalφ-const : ∀ a x → evalφ (const a) x ≈ φ a
evalφ-const a x = Evaluation.const-homo x a

evalφ-X : ∀ x → evalφ X x ≈ x
evalφ-X x = Evaluation.X-homo x

-- The unit: the constant polynomial 1 evaluates to φ 1 = 1.
evalφ-1 : ∀ x → evalφ (const (CommutativeRing.1# R)) x ≈ 1#
evalφ-1 x = trans (evalφ-const (CommutativeRing.1# R) x) H.1#-homo
