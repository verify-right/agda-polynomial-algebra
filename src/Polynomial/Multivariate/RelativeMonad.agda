{-# OPTIONS --safe --without-K #-}

-- Polynomials with substitution are a relative monad on Fin : ℕ → Set. The
-- laws of renaming variables follow.
-- Reference: T. Altenkirch, J. Chapman, T. Uustalu, Monads need not be
-- endofunctors, 2015, https://arxiv.org/abs/1412.7148.
open import Algebra.Bundles using (CommutativeRing)

module Polynomial.Multivariate.RelativeMonad {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Function.Base using (_∘_)
open import Polynomial.Multivariate R
import Shape.Monad as Monad

subst-cong : ∀ n m {p q : Poly n} {σ τ : Fin n → Poly m} → ≈ᵐ n p q → (∀ i → ≈ᵐ m (σ i) (τ i)) →
  ≈ᵐ m (subst n m p σ) (subst n m q τ)
subst-cong n m {p} {q} {σ} {τ} e s = trans (IsRingHomomorphism.⟦⟧-cong (subst-hom n m σ) e) (E.ev-ρ-cong m n τ σ s q)
  where open CommutativeRing (Multi m) using (trans); open import Algebra.Morphism.Structures using (IsRingHomomorphism)

isRelativeMonad : Monad.IsRelativeMonad {J = Fin} {T = Poly} (λ {n} → ≈ᵐ n) var (λ {n} {m} → subst n m)
isRelativeMonad = record
  { isEquivalence = λ {n} → CommutativeRing.isEquivalence (Multi n)
  ; >>=-cong      = λ {n} {m} → subst-cong n m
  ; >>=-identityˡ = λ {n} {m} i σ → subst-var n m σ i
  ; >>=-identityʳ = λ {n} p → subst-identity n p
  ; >>=-assoc     = λ {n} {m} {k} p σ τ → subst-subst n m k p σ τ }

rename : ∀ {n m} → (Fin n → Fin m) → Poly n → Poly m
rename {n} {m} f p = subst n m p (var ∘ f)

rename-∘ : ∀ {n m k} (g : Fin m → Fin k) (f : Fin n → Fin m) (p : Poly n) → ≈ᵐ k (rename (g ∘ f) p) (rename g (rename f p))
rename-∘ g f p = Monad.rename-∘ isRelativeMonad g f p

subst-rename : ∀ {n m k} (σ : Fin m → Poly k) (f : Fin n → Fin m) (p : Poly n) →
  ≈ᵐ k (subst m k (rename f p) σ) (subst n k p (σ ∘ f))
subst-rename {k = k} σ f p = Monad.>>=-after-rename isRelativeMonad {k = k} σ f p
