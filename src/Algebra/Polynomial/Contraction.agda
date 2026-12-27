{-# OPTIONS --safe --without-K #-}
-- Contraction and expansion: every P-th coefficient of a polynomial, for P = m + 1, over any commutative ring.
--
--   contract (Σ pᵢ Xⁱ) = Σ p_{iP} Xⁱ,        expand b = b(X^P).
-- Contraction is additive, and contract (b(X^P)·q) = b · contract q (`contract-expand-*`): it is linear over the
-- polynomials in X^P. If only the exponents divisible by P occur in p, then p = expand (contract p) (`expand-contract`).
-- So for a = b(X^P), contraction turns aⁿ into bⁿ (`contract-power`) and Bézout data for a₁, a₂ into Bézout data
-- for b₁, b₂ (`contract-coprime`). P need not be prime or the characteristic.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b) `Polynomial.contract`,
--   `Polynomial.contract_mul_expand`, `Polynomial.expand_contract'` (Mathlib/Algebra/Polynomial/Expand.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base using (ℕ)
module Algebra.Polynomial.Contraction {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (m : ℕ)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Congruence isRing using (Coprime; bezout-data; power)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility as ∣ᴺ using (_∣?_; divides) renaming (_∣_ to _∣ᴺ_)
open import Data.List.Base using ([]; _∷_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

P : ℕ
P = suc m

-- Skip k coefficients, take one, then skip m between any two.
from : ℕ → Poly → Poly
from k [] = []
from zero (x ∷ p) = x ∷ from m p
from (suc k) (x ∷ p) = from k p

contract : Poly → Poly
contract = from 0

-- X^k · p.
shiftBy : ℕ → Poly → Poly
shiftBy zero p = p
shiftBy (suc k) p = 0# ∷ shiftBy k p

expand : Poly → Poly
expand [] = []
expand (x ∷ b) = x ∷ shiftBy m (expand b)

------------------------------------------------------------------------
-- Contraction.

coeff-from : ∀ k p n → coeff (from k p) n ≡ coeff p (k ℕ.+ n ℕ.* P)
coeff-from k [] n = refl
coeff-from zero (x ∷ p) zero = refl
coeff-from zero (x ∷ p) (suc n) = coeff-from m p n
coeff-from (suc k) (x ∷ p) n = coeff-from k p n

coeff-contract : ∀ p n → coeff (contract p) n ≡ coeff p (n ℕ.* P)
coeff-contract = coeff-from 0

contract-cong : ∀ {p q} → p ≈ₚ q → contract p ≈ₚ contract q
contract-cong {p} {q} e = coeffs λ n → trans (coeff-contract p n) (trans (at e (n ℕ.* P)) (sym (coeff-contract q n)))

contract-+ : ∀ p q → contract (p +ₚ q) ≈ₚ contract p +ₚ contract q
contract-+ p q = coeffs λ n → trans (coeff-contract (p +ₚ q) n) (trans (coeff-+ p q (n ℕ.* P))
  (sym (trans (coeff-+ (contract p) (contract q) n) (cong₂ _+_ (coeff-contract p n) (coeff-contract q n)))))

contract-· : ∀ a p → contract (a · p) ≈ₚ a · contract p
contract-· a p = coeffs λ n → trans (coeff-contract (a · p) n) (trans (coeff-· a p (n ℕ.* P))
  (sym (trans (coeff-· a (contract p) n) (cong (a *_) (coeff-contract p n)))))

private
  from-shift : ∀ k r → from k (shiftBy k r) ≡ contract r
  from-shift zero r = refl
  from-shift (suc k) r = from-shift k r

  shiftBy-* : ∀ k s r → shiftBy k s *ₚ r ≈ₚ shiftBy k (s *ₚ r)
  shiftBy-* zero s r = ≈-refl
  shiftBy-* (suc k) s r = ≈-trans (shift-* (shiftBy k s) r) (cons-cong refl (shiftBy-* k s r))

contract-expand-* : ∀ b q → contract (expand b *ₚ q) ≈ₚ b *ₚ contract q
contract-expand-* [] q = ≈-refl
contract-expand-* (x ∷ b) q = begin
  contract (x · q +ₚ (0# ∷ shiftBy m (expand b) *ₚ q))
    ≈⟨ contract-+ (x · q) (0# ∷ shiftBy m (expand b) *ₚ q) ⟩
  contract (x · q) +ₚ contract (0# ∷ shiftBy m (expand b) *ₚ q)
    ≈⟨ +-cong (contract-· x q) (contract-cong (cons-cong refl (shiftBy-* m (expand b) q))) ⟩
  x · contract q +ₚ (0# ∷ from m (shiftBy m (expand b *ₚ q)))
    ≈⟨ +-cong (≈-refl {x · contract q}) (cons-cong refl (≈-trans (≡⇒≈ (from-shift m (expand b *ₚ q))) (contract-expand-* b q))) ⟩
  (x ∷ b) *ₚ contract q ∎
  where
  ≡⇒≈ : ∀ {p q} → p ≡ q → p ≈ₚ q
  ≡⇒≈ refl = ≈-refl

------------------------------------------------------------------------
-- Polynomials in X^P.

private
  coeff-shiftBy : ∀ k r n → coeff (shiftBy k r) (k ℕ.+ n) ≡ coeff r n
  coeff-shiftBy zero r n = refl
  coeff-shiftBy (suc k) r n = coeff-shiftBy k r n

  coeff-expand : ∀ b n → coeff (expand b) (n ℕ.* P) ≡ coeff b n
  coeff-expand [] n = refl
  coeff-expand (x ∷ b) zero = refl
  coeff-expand (x ∷ b) (suc n) = trans (coeff-shiftBy m (expand b) (n ℕ.* P)) (coeff-expand b n)

  -- The coefficients of X^k·r vanish at j if those of r vanish at j − k.
  shiftBy-zero : ∀ k r j → (∀ i → k ℕ.+ i ≡ j → coeff r i ≡ 0#) → coeff (shiftBy k r) j ≡ 0#
  shiftBy-zero zero r j h = h j refl
  shiftBy-zero (suc k) r zero h = refl
  shiftBy-zero (suc k) r (suc j) h = shiftBy-zero k r j (λ i e → h i (cong suc e))

  expand-other : ∀ b n → ¬ P ∣ᴺ n → coeff (expand b) n ≡ 0#
  expand-other [] n h = refl
  expand-other (x ∷ b) zero h = ⊥-elim (h (divides 0 refl))
  expand-other (x ∷ b) (suc j) h = shiftBy-zero m (expand b) j
    (λ i e → expand-other b i (λ d → h (subst (P ∣ᴺ_) (cong suc e) (∣ᴺ.∣m∣n⇒∣m+n ∣ᴺ.∣-refl d))))

expand-contract : ∀ p → (∀ n → ¬ P ∣ᴺ n → coeff p n ≡ 0#) → expand (contract p) ≈ₚ p
expand-contract p support = coeffs go
  where
  go : ∀ n → coeff (expand (contract p)) n ≡ coeff p n
  go n with P ∣? n
  ... | yes (divides k refl) = trans (coeff-expand (contract p) k) (coeff-contract p k)
  ... | no h = trans (expand-other (contract p) n h) (sym (support n h))

contract-power : ∀ {a b} → expand b ≈ₚ a → ∀ n → contract (power a n) ≈ₚ power b n
contract-power e zero = ≈-refl
contract-power {a} {b} e (suc n) = ≈-trans (contract-cong (*-congˡ (power a n) (≈-sym e)))
  (≈-trans (contract-expand-* b (power a n)) (*-congʳ b (contract-power {a} {b} e n)))

contract-coprime : ∀ {a₁ a₂ b₁ b₂} → expand b₁ ≈ₚ a₁ → expand b₂ ≈ₚ a₂ → Coprime a₁ a₂ → Coprime b₁ b₂
contract-coprime {a₁} {a₂} {b₁} {b₂} e₁ e₂ (bezout-data s t h) = bezout-data (contract s) (contract t) (begin
  const 1#                                      ≈⟨ contract-cong h ⟩
  contract (s *ₚ a₁ +ₚ t *ₚ a₂)                 ≈⟨ contract-+ (s *ₚ a₁) (t *ₚ a₂) ⟩
  contract (s *ₚ a₁) +ₚ contract (t *ₚ a₂)      ≈⟨ +-cong (term s e₁) (term t e₂) ⟩
  contract s *ₚ b₁ +ₚ contract t *ₚ b₂          ∎)
  where
  term : ∀ {a b} s → expand b ≈ₚ a → contract (s *ₚ a) ≈ₚ contract s *ₚ b
  term {a} {b} s e = ≈-trans (contract-cong (≈-trans (*-comm s a) (*-congˡ s (≈-sym e))))
    (≈-trans (contract-expand-* b s) (*-comm b (contract s)))
