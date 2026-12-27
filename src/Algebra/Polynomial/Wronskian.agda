{-# OPTIONS --safe --without-K #-}
-- The Wronskian W(a, b) = a b′ − a′ b of two polynomials, over any commutative ring.
--
--   * W(b, a) = −W(a, b) (`W-swap`).
--   * If a + b = c, then W(a, b) = W(a, c) = W(c, b) (`W-sumʳ`, `W-sumˡ`). If a + b + c = 0, then
--     W(a, b) = W(b, c) = W(c, a) (`W-rotate`).
--   * deg W(a, b) < deg a + deg b (`W-below`): each of the two products has a factor that lost a degree.
--   * A common divisor of a and a′, or of b and b′, divides W(a, b) (`W-divisorˡ`, `W-divisorʳ`).
--   * W(aᵐ⁺¹, bⁿ⁺¹) = aᵐ bⁿ ((n + 1) a b′ − (m + 1) a′ b) (`W-power`).
-- Reference: N. Snyder, "An alternate proof of Mason's theorem", Elem. Math. 55 (2000), 93–94.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b) `Polynomial.wronskian`,
--   `Polynomial.natDegree_wronskian_lt_add`, `Polynomial.wronskian_eq_of_sum_zero` (Mathlib/RingTheory/Polynomial/Wronskian.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.Wronskian {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing hiding (_+_)
open import Algebra.Polynomial.Congruence isRing using (power)
open import Algebra.Polynomial.CoprimeDivisors isRing using (∣-+; ∣-*ˡ; ∣-*ʳ; ∣-neg)
open import Algebra.Polynomial.DegreeBound isRing using (Below; below-+; below-neg; below-*; below-cong; below-mono)
open import Algebra.Polynomial.Derivative isRing
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (semiring)
open import Algebra.Properties.Semiring.Mult semiring renaming (_×_ to _×ᴺ_) using ()
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_; :-_; _:-_)
open import Data.Nat.Base using (ℕ; suc; _+_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using ([])
open import Relation.Binary.PropositionalEquality using (subst)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

W : Poly → Poly → Poly
W a b = a *ₚ b ′ +ₚ (-ₚ (a ′ *ₚ b))

W-cong : ∀ {a a₁ b b₁} → a ≈ₚ a₁ → b ≈ₚ b₁ → W a b ≈ₚ W a₁ b₁
W-cong e f = +-cong (*-cong e (deriv-cong f)) (neg-cong (*-cong (deriv-cong e) f))

W-swap : ∀ a b → W b a ≈ₚ -ₚ W a b
W-swap a b = P.solve 4 (λ a a′ b b′ → b :* a′ :- b′ :* a := :- (a :* b′ :- a′ :* b)) ≈-refl a (a ′) b (b ′)

W-zeroˡ : ∀ {a} b → a ≈ₚ [] → W a b ≈ₚ []
W-zeroˡ b z = +-cong (zero-* (b ′) z) (neg-cong (zero-* b (deriv-cong z)))

W-zeroʳ : ∀ {b} a → b ≈ₚ [] → W a b ≈ₚ []
W-zeroʳ {b} a z = ≈-trans (W-swap b a) (neg-cong (W-zeroˡ a z))

------------------------------------------------------------------------
-- The Wronskians of a, b and their sum.

W-sumʳ : ∀ {a b c} → a +ₚ b ≈ₚ c → W a c ≈ₚ W a b
W-sumʳ {a} {b} {c} e = begin
  W a c                                            ≈⟨ W-cong (≈-refl {a}) (≈-sym e) ⟩
  W a (a +ₚ b)                                     ≈⟨ +-cong (*-congʳ a (deriv-+ a b)) ≈-refl ⟩
  a *ₚ (a ′ +ₚ b ′) +ₚ (-ₚ (a ′ *ₚ (a +ₚ b)))      ≈⟨ P.solve 4 (λ a a′ b b′ → a :* (a′ :+ b′) :- a′ :* (a :+ b) := a :* b′ :- a′ :* b) ≈-refl a (a ′) b (b ′) ⟩
  W a b                                            ∎

W-sumˡ : ∀ {a b c} → a +ₚ b ≈ₚ c → W c b ≈ₚ W a b
W-sumˡ {a} {b} {c} e = begin
  W c b                                            ≈⟨ W-cong (≈-sym e) (≈-refl {b}) ⟩
  W (a +ₚ b) b                                     ≈⟨ +-cong ≈-refl (neg-cong (*-congˡ b (deriv-+ a b))) ⟩
  (a +ₚ b) *ₚ b ′ +ₚ (-ₚ ((a ′ +ₚ b ′) *ₚ b))      ≈⟨ P.solve 4 (λ a a′ b b′ → (a :+ b) :* b′ :- (a′ :+ b′) :* b := a :* b′ :- a′ :* b) ≈-refl a (a ′) b (b ′) ⟩
  W a b                                            ∎

-- W(b, c) = W(a, b) + b (a + b + c)′ − b′ (a + b + c).
W-rotate : ∀ {a b c} → a +ₚ b +ₚ c ≈ₚ [] → W b c ≈ₚ W a b
W-rotate {a} {b} {c} e = begin
  W b c
    ≈⟨ P.solve 6 (λ a a′ b b′ c c′ → b :* c′ :- b′ :* c :=
         (a :* b′ :- a′ :* b) :+ (b :* (a′ :+ b′ :+ c′) :- b′ :* (a :+ b :+ c))) ≈-refl a (a ′) b (b ′) c (c ′) ⟩
  W a b +ₚ (b *ₚ (a ′ +ₚ b ′ +ₚ c ′) +ₚ (-ₚ (b ′ *ₚ (a +ₚ b +ₚ c))))
    ≈⟨ +-cong ≈-refl (+-cong (≈-trans (*-congʳ b e′) (*-zeroʳ b)) (neg-cong (≈-trans (*-congʳ (b ′) e) (*-zeroʳ (b ′))))) ⟩
  W a b +ₚ []
    ≈⟨ +-identityʳₚ (W a b) ⟩
  W a b ∎
  where
  e′ : a ′ +ₚ b ′ +ₚ c ′ ≈ₚ []
  e′ = ≈-trans (≈-sym (≈-trans (deriv-+ (a +ₚ b) c) (+-cong (deriv-+ a b) ≈-refl))) (deriv-cong e)

------------------------------------------------------------------------
-- Degree and divisors.

-- deg a ≤ m and deg b ≤ n give deg W(a, b) < m + n.
W-below : ∀ {a b m n} → Below a (suc m) → Below b (suc n) → Below (W a b) (m + n)
W-below {a} {b} {m} {n} B C = below-+ (below-* B (deriv-below C))
  (below-neg (below-cong (*-comm b (a ′)) (subst (Below (b *ₚ a ′)) (ℕP.+-comm n m) (below-* C (deriv-below B)))))

W-divisorˡ : ∀ {u a} b → u ∣ a → u ∣ a ′ → u ∣ W a b
W-divisorˡ b h h′ = ∣-+ (∣-*ʳ (b ′) h) (∣-neg (∣-*ʳ b h′))

W-divisorʳ : ∀ {u b} a → u ∣ b → u ∣ b ′ → u ∣ W a b
W-divisorʳ a h h′ = ∣-+ (∣-*ˡ a h′) (∣-neg (∣-*ˡ (a ′) h))

------------------------------------------------------------------------
-- Powers.

W-power : ∀ a b m n → W (power a (suc m)) (power b (suc n)) ≈ₚ
  (power a m *ₚ power b n) *ₚ ((suc n ×ᴺ 1#) · (a *ₚ b ′) +ₚ (-ₚ ((suc m ×ᴺ 1#) · (a ′ *ₚ b))))
W-power a b m n = begin
  W (a *ₚ p) (b *ₚ q)
    ≈⟨ +-cong (*-congʳ (a *ₚ p) (scalar q b n (deriv-power b n))) (neg-cong (*-congˡ (b *ₚ q) (scalar p a m (deriv-power a m)))) ⟩
  (a *ₚ p) *ₚ (q *ₚ b ′ *ₚ l) +ₚ (-ₚ ((p *ₚ a ′ *ₚ k) *ₚ (b *ₚ q)))
    ≈⟨ P.solve 8 (λ a a′ b b′ p q k l → (a :* p) :* (q :* b′ :* l) :- (p :* a′ :* k) :* (b :* q) :=
         (p :* q) :* (a :* b′ :* l :- a′ :* b :* k)) ≈-refl a (a ′) b (b ′) p q k l ⟩
  (p *ₚ q) *ₚ (a *ₚ b ′ *ₚ l +ₚ (-ₚ (a ′ *ₚ b *ₚ k)))
    ≈⟨ *-congʳ (p *ₚ q) (+-cong (*-const (a *ₚ b ′) _) (neg-cong (*-const (a ′ *ₚ b) _))) ⟩
  (p *ₚ q) *ₚ ((suc n ×ᴺ 1#) · (a *ₚ b ′) +ₚ (-ₚ ((suc m ×ᴺ 1#) · (a ′ *ₚ b)))) ∎
  where
  p = power a m
  q = power b n
  k = const (suc m ×ᴺ 1#)
  l = const (suc n ×ᴺ 1#)
  scalar : ∀ r c j → power c (suc j) ′ ≈ₚ (suc j ×ᴺ 1#) · (r *ₚ c ′) → power c (suc j) ′ ≈ₚ r *ₚ c ′ *ₚ const (suc j ×ᴺ 1#)
  scalar r c j e = ≈-trans e (≈-sym (*-const (r *ₚ c ′) _))
