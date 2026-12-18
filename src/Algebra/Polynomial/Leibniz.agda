{-# OPTIONS --safe --without-K #-}
-- Coefficients of products and the Leibniz rule for Hasse derivatives.
--
-- Over a commutative ring, the coefficients of a product are the Cauchy
-- convolution of the coefficients:
--   coeff (p q) k = Σ_{i ≤ k} coeff p i · coeff q (k − i)        (`coeff-*`).
-- The k-th Taylor coefficient of f at a is its k-th Hasse derivative at a,
-- D⁽ᵏ⁾f(a) (`Algebra.Polynomial.Taylor.taylor`). Taylor expansion is
-- composition with X + a, a ring homomorphism (`compose-*`), so
--   D⁽ᵏ⁾(f g)(a) = Σ_{i ≤ k} D⁽ⁱ⁾f(a) · D⁽ᵏ⁻ⁱ⁾g(a)                  (`leibniz`),
-- the Leibniz rule for Hasse derivatives evaluated at every point a.
-- No binomial identity is needed: the generating function of the jets is
-- multiplicative.
-- Reference: H. Hasse, "Theorie der höheren Differentiale in einem
-- algebraischen Funktionenkörper", J. reine angew. Math. 175 (1936);
-- Mathlib `Polynomial.hasseDeriv_mul` (the identity of polynomials).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.Leibniz {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Taylor isRing using (taylor; compose-*)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityʳ; +-identityˡ; zeroˡ; zeroʳ) renaming (+-assoc to +-assocᴬ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

-- Σ_{i ≤ k} f i.
up : ℕ → (ℕ → A) → A
up zero f = f 0
up (suc k) f = up k f + f (suc k)

private
  up-shift : ∀ k (f : ℕ → A) → up (suc k) f ≡ f 0 + up k (λ i → f (suc i))
  up-shift zero f = refl
  up-shift (suc k) f = trans (cong (_+ f (suc (suc k))) (up-shift k f)) (+-assocᴬ (f 0) _ _)

  up-zero : ∀ k → up k (λ _ → 0#) ≡ 0#
  up-zero zero = refl
  up-zero (suc k) = trans (+-identityʳ _) (up-zero k)

  up-cong : ∀ k {f g : ℕ → A} → (∀ i → f i ≡ g i) → up k f ≡ up k g
  up-cong zero e = e 0
  up-cong (suc k) e = cong₂ _+_ (up-cong k e) (e (suc k))

-- Cauchy product of coefficient sequences.
convolve : Poly → Poly → ℕ → A
convolve p q k = up k (λ i → coeff p i * coeff q (k ∸ i))

coeff-* : ∀ p q k → coeff (p *ₚ q) k ≡ convolve p q k
coeff-* [] q k = sym (trans (up-cong k (λ i → zeroˡ (coeff q (k ∸ i)))) (up-zero k))
coeff-* (a ∷ p) q zero = trans (coeff-*-cons a p q zero) (+-identityʳ _)
coeff-* (a ∷ p) q (suc k) = trans (coeff-*-cons a p q (suc k))
  (trans (cong (a * coeff q (suc k) +_) (coeff-* p q k))
    (sym (up-shift k (λ i → coeff (a ∷ p) i * coeff q (suc k ∸ i)))))

-- The Leibniz rule for Hasse derivatives at a point.
leibniz : ∀ a f g k →
  coeff (taylor a (f *ₚ g)) k ≡ up k (λ i → coeff (taylor a f) i * coeff (taylor a g) (k ∸ i))
leibniz a f g k = trans (at (compose-* f g (a ∷ 1# ∷ [])) k) (coeff-* (taylor a f) (taylor a g) k)
