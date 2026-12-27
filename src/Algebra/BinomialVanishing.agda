{-# OPTIONS --safe --without-K #-}
-- (x + y)^n = x^n + y^n when the middle binomial coefficients vanish.
--
-- In a commutative ring R, if C(n, i)·1 = 0 for all 0 < i < n, then every
-- middle term of the binomial expansion of (x + y)^n vanishes, so
--   (x + y)^n = x^n + y^n                                (`binomial-vanishing`).
-- The hypothesis holds for n = p prime and p·1 = 0 (see `Algebra.Frobenius`),
-- and for n = |F| in a finite field F (`Algebra.Polynomial.FiniteFieldBinomial`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter V, §5.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.BinomialVanishing {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Nat.Combinatorics using (_C_; nCn≡1)
open import Data.Fin.Base using (Fin; toℕ; inject₁; fromℕ)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (toℕ-inject₁; toℕ-fromℕ; toℕ<n)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Properties.CommutativeSemiring.Binomial commutativeSemiring as Binomial
open import Algebra.Properties.Semiring.Binomial semiring using (binomialTerm)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-assoc-*; ×-congʳ; ×-homo-1)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum; sum-init-last; sum-cong-≋)
open import Relation.Binary.Reasoning.Setoid setoid

-- Hypothesis: C(n, i)·1 = 0 for 0 < i < n.
Vanishing : ℕ → Set _
Vanishing n = ∀ i → 0 ℕ.< i → i ℕ.< n → (n C i) × 1# ≈ 0#

binomial-vanishing : ∀ n → Vanishing (suc n) → ∀ x y → (x + y) ^ suc n ≈ x ^ suc n + y ^ suc n
binomial-vanishing n van x y = begin
  (x + y) ^ suc n                                  ≈⟨ Binomial.theorem (suc n) x y ⟩
  sum t                                            ≈⟨ refl ⟩
  t Fin.zero + sum (λ i → t (Fin.suc i))           ≈⟨ +-cong head (sum-init-last (λ i → t (Fin.suc i))) ⟩
  y ^ suc n + (sum (λ i → t (Fin.suc (inject₁ i))) + t (Fin.suc (fromℕ n)))
                                                   ≈⟨ +-congˡ (+-cong (trans (sum-cong-≋ middle) (sum-zero n)) last) ⟩
  y ^ suc n + (0# + x ^ suc n)                     ≈⟨ trans (+-congˡ (+-identityˡ _)) (+-comm _ _) ⟩
  x ^ suc n + y ^ suc n                            ∎
  where
  t = binomialTerm x y (suc n)
  head : t Fin.zero ≈ y ^ suc n
  head = trans (×-homo-1 _) (*-identityˡ _)
  -- m × z = (m × 1) * z = 0
  vanish : ∀ i → 0 ℕ.< i → i ℕ.< suc n → ∀ z → (suc n C i) × z ≈ 0#
  vanish i 0<i i<n z = begin
    (suc n C i) × z                ≈⟨ ×-congʳ (suc n C i) (sym (*-identityˡ z)) ⟩
    (suc n C i) × (1# * z)         ≈⟨ sym (×-assoc-* (suc n C i) 1# z) ⟩
    ((suc n C i) × 1#) * z         ≈⟨ *-congʳ (van i 0<i i<n) ⟩
    0# * z                         ≈⟨ zeroˡ z ⟩
    0#                             ∎
  middle : ∀ i → t (Fin.suc (inject₁ i)) ≈ 0#
  middle i = vanish (toℕ (Fin.suc (inject₁ i))) (ℕ.s≤s ℕ.z≤n)
    (P.subst (ℕ._< suc n) (P.sym (P.cong suc (toℕ-inject₁ i))) (ℕ.s≤s (toℕ<n i))) _
  last : t (Fin.suc (fromℕ n)) ≈ x ^ suc n
  last = begin
    (suc n C toℕ (Fin.suc (fromℕ n))) × (x ^ toℕ (Fin.suc (fromℕ n)) * y ^ (suc n ℕ.∸ toℕ (Fin.suc (fromℕ n))))
      ≈⟨ reflexive (P.cong (λ k → (suc n C k) × (x ^ k * y ^ (suc n ℕ.∸ k))) (P.cong suc (toℕ-fromℕ n))) ⟩
    (suc n C suc n) × (x ^ suc n * y ^ (suc n ℕ.∸ suc n))
      ≈⟨ reflexive (P.cong (λ c → c × (x ^ suc n * y ^ (suc n ℕ.∸ suc n))) (nCn≡1 (suc n))) ⟩
    1 × (x ^ suc n * y ^ (n ℕ.∸ n))
      ≈⟨ trans (×-homo-1 _) (trans (*-congˡ (reflexive (P.cong (y ^_) (ℕP.n∸n≡0 n)))) (*-identityʳ _)) ⟩
    x ^ suc n ∎
  sum-zero : ∀ m → sum {m} (λ _ → 0#) ≈ 0#
  sum-zero zero = refl
  sum-zero (suc m) = trans (+-identityˡ _) (sum-zero m)
