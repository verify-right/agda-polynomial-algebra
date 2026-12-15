{-# OPTIONS --safe --without-K #-}
-- Evaluation of a polynomial R[X] in a commutative ring S at a point x ∈ S, along a ring homomorphism φ : R → S:
--     evalφ (a₀ + a₁X + …) x = φ a₀ + φ a₁ x + …                         (Horner's rule).
-- `evalφ` respects `_≈ₚ_` and is a ring homomorphism R[X] → S for each x (`evalφ-+`, `evalφ-*`), with
-- `evalφ (const a) x = φ a`, `evalφ X x = x`. This is the universal property of R[X] used for substitution
-- (`Polynomial.Multivariate`). Reference: S. Lang, Algebra, rev. 3rd ed., Chapter IV, Prop. 1.1.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Polynomial.ListEval {c ℓ c′ ℓ′} (R : CommutativeRing c ℓ) (S : CommutativeRing c′ ℓ′)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) φ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (+_)
import Polynomial.ListRing R as P
open P using (Poly; _≈ₚ_; _+ₚ_; _*ₚ_; _·_; coeffs; at; coeff; const; X; ≈-head; ≈-tail)
open CommutativeRing S using (Carrier; _≈_; _+_; _*_; 0#; 1#; refl; sym; trans; zeroʳ; +-identityˡ; +-identityʳ)
  renaming (+-cong to +ˢ-cong; *-cong to *ˢ-cong)
open import Polynomial.IntegerSolver S using (solve; _:=_; _:+_; _:*_; con)
module H = IsRingHomomorphism hom

evalφ : Poly → Carrier → Carrier
evalφ [] x = 0#
evalφ (a ∷ p) x = φ a + x * evalφ p x

private
  +ʳ : ∀ {a y y′} → y ≈ y′ → a + y ≈ a + y′
  +ʳ e = +ˢ-cong refl e
  *ʳ : ∀ {a y y′} → y ≈ y′ → a * y ≈ a * y′
  *ʳ e = *ˢ-cong refl e

evalφ-zero : ∀ {p} x → p ≈ₚ [] → evalφ p x ≈ 0#
evalφ-zero {[]} x e = refl
evalφ-zero {a ∷ p} x e = trans (+ˢ-cong (trans (H.⟦⟧-cong (at e zero)) H.0#-homo) (*ʳ (evalφ-zero {p} x (coeffs λ n → at e (suc n)))))
  (trans (+ʳ (zeroʳ x)) (+-identityˡ 0#))

evalφ-cong : ∀ {p q} x → p ≈ₚ q → evalφ p x ≈ evalφ q x
evalφ-cong {[]} {q} x e = sym (evalφ-zero x (P.≈-sym e))
evalφ-cong {a ∷ p} {[]} x e = evalφ-zero x e
evalφ-cong {a ∷ p} {b ∷ q} x e = +ˢ-cong (H.⟦⟧-cong (≈-head e)) (*ʳ (evalφ-cong x (≈-tail e)))

evalφ-+ : ∀ p q x → evalφ (p +ₚ q) x ≈ evalφ p x + evalφ q x
evalφ-+ [] q x = sym (+-identityˡ _)
evalφ-+ (a ∷ p) [] x = sym (+-identityʳ _)
evalφ-+ (a ∷ p) (b ∷ q) x = trans (+ˢ-cong (H.+-homo a b) (*ʳ (evalφ-+ p q x)))
  (solve 5 (λ a b x u v → (a :+ b) :+ x :* (u :+ v) := (a :+ x :* u) :+ (b :+ x :* v)) refl (φ a) (φ b) x (evalφ p x) (evalφ q x))

evalφ-· : ∀ a p x → evalφ (a · p) x ≈ φ a * evalφ p x
evalφ-· a [] x = sym (zeroʳ (φ a))
evalφ-· a (b ∷ p) x = trans (+ˢ-cong (H.*-homo a b) (*ʳ (evalφ-· a p x)))
  (solve 4 (λ a b x u → a :* b :+ x :* (a :* u) := a :* (b :+ x :* u)) refl (φ a) (φ b) x (evalφ p x))

evalφ-* : ∀ p q x → evalφ (p *ₚ q) x ≈ evalφ p x * evalφ q x
evalφ-* [] q x = sym (CommutativeRing.zeroˡ S _)
evalφ-* (a ∷ p) q x = trans (evalφ-+ (a · q) (CommutativeRing.0# R ∷ p *ₚ q) x)
  (trans (+ˢ-cong (evalφ-· a q x) (+ˢ-cong H.0#-homo (*ʳ (evalφ-* p q x))))
  (solve 4 (λ a x u v → a :* v :+ (con (+ 0) :+ x :* (u :* v)) := (a :+ x :* u) :* v) refl (φ a) x (evalφ p x) (evalφ q x)))

evalφ-const : ∀ a x → evalφ (const a) x ≈ φ a
evalφ-const a x = trans (+ʳ (zeroʳ x)) (+-identityʳ (φ a))

evalφ-X : ∀ x → evalφ X x ≈ x
evalφ-X x = trans (+ˢ-cong H.0#-homo (*ʳ (evalφ-const (CommutativeRing.1# R) x))) (trans (+ˢ-cong refl (*ʳ H.1#-homo)) (solve 1 (λ x → con (+ 0) :+ x :* con (+ 1) := x) refl x))
