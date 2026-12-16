{-# OPTIONS --safe --without-K #-}
-- Finite sums Σ_{d<n} f d over a commutative ring, with the index running over ℕ below a bound.
--   sumN (n+1) f = sumN n f + f n  (terms are added at the top).
-- Laws: congruence, additivity, scalar multiplication, vanishing, interchange of two sums (Fubini), and
-- collapsing a sum with one non-zero term.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.BoundedSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _+_; _*_; 0#; _≈_; refl; sym; trans; +-identityˡ; +-identityʳ; zeroʳ; zeroˡ; +-assoc; +-comm; distribˡ; distribʳ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as ≡
import Polynomial.IntegerSolver R as S
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

sumN : ℕ → (ℕ → Carrier) → Carrier
sumN zero f = 0#
sumN (suc n) f = sumN n f + f n

sumN-cong : ∀ n {f g : ℕ → Carrier} → (∀ d → d < n → f d ≈ g d) → sumN n f ≈ sumN n g
sumN-cong zero e = refl
sumN-cong (suc n) e = +ᴿ-cong (sumN-cong n (λ d lt → e d (NP.m<n⇒m<1+n lt))) (e n (NP.n<1+n n))

sumN-zero : ∀ n (f : ℕ → Carrier) → (∀ d → d < n → f d ≈ 0#) → sumN n f ≈ 0#
sumN-zero zero f z = refl
sumN-zero (suc n) f z = trans (+ᴿ-cong (sumN-zero n f (λ d lt → z d (NP.m<n⇒m<1+n lt))) (z n (NP.n<1+n n))) (+-identityˡ 0#)

sumN-+ : ∀ n (f g : ℕ → Carrier) → sumN n (λ d → f d + g d) ≈ sumN n f + sumN n g
sumN-+ zero f g = sym (+-identityˡ 0#)
sumN-+ (suc n) f g = trans (+ᴿ-cong (sumN-+ n f g) refl)
  (S.solve 4 (λ a b c d → (a S.:+ b) S.:+ (c S.:+ d) S.:= (a S.:+ c) S.:+ (b S.:+ d)) refl (sumN n f) (sumN n g) (f n) (g n))

sumN-scale : ∀ n x (f : ℕ → Carrier) → x * sumN n f ≈ sumN n (λ d → x * f d)
sumN-scale zero x f = zeroʳ x
sumN-scale (suc n) x f = trans (distribˡ x (sumN n f) (f n)) (+ᴿ-cong (sumN-scale n x f) refl)

-- Interchange of the order of summation.
sumN-swap : ∀ n m (f : ℕ → ℕ → Carrier) → sumN n (λ i → sumN m (λ j → f i j)) ≈ sumN m (λ j → sumN n (λ i → f i j))
sumN-swap zero m f = sym (sumN-zero m (λ j → 0#) (λ _ _ → refl))
sumN-swap (suc n) m f = trans (+ᴿ-cong (sumN-swap n m f) refl) (sym (sumN-+ m (λ j → sumN n (λ i → f i j)) (λ j → f n j)))

-- A sum with one non-zero term.
sumN-single : ∀ n (f : ℕ → Carrier) q → q < n → (∀ d → d < n → d ≡.≢ q → f d ≈ 0#) → sumN n f ≈ f q
sumN-single zero f q () off
sumN-single (suc n) f q q<n off with NP.<-cmp q n
... | tri< a _ _ = trans (+ᴿ-cong (sumN-single n f q a (λ d lt ne → off d (NP.m<n⇒m<1+n lt) ne)) (off n (NP.n<1+n n) (λ e → NP.<⇒≢ a (≡.sym e)))) (+-identityʳ _)
... | tri≈ _ eq _ = trans (+ᴿ-cong (sumN-zero n f (λ d lt → off d (NP.m<n⇒m<1+n lt) (λ e → NP.<⇒≢ lt (≡.trans e eq)))) (≡-cong (≡.sym eq))) (+-identityˡ _)
  where ≡-cong : ∀ {a b} → a ≡.≡ b → f a ≈ f b
        ≡-cong ≡.refl = refl
... | tri> _ _ b = ⊥-elim (NP.≤⇒≯ (NP.≤-pred q<n) b)
