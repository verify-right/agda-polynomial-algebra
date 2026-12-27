{-# OPTIONS --safe --without-K #-}
-- Divisors of coprime polynomials, over any commutative ring.
--
-- Coprimality is Bézout data 1 ≈ₚ s·a + t·b (`Congruence.Coprime`). It passes to divisors (`coprime-divisors`) and from
-- a, b to a, a + b and back (`coprime-sum`, `coprime-difference`). Three pairwise coprime divisors of w have a product
-- that divides w (`three-divide`), and a divisor of b·c coprime to b divides c (`coprime-cancel`, Euclid's lemma).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter II, §2 and §5.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b) `IsCoprime.dvd_of_dvd_mul_left`,
--   `IsCoprime.mul_dvd` (Mathlib/RingTheory/Coprime/Basic.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.CoprimeDivisors {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Congruence isRing
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_; :-_; _:-_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

------------------------------------------------------------------------
-- Divisibility.

∣-refl : ∀ {p} → p ∣ p
∣-refl {p} = divides (const 1#) (≈-sym (*-identityˡ p))

∣-trans : ∀ {p q r} → p ∣ q → q ∣ r → p ∣ r
∣-trans {p} (divides j e) (divides k f) = divides (k *ₚ j) (≈-trans f (≈-trans (*-congʳ k e) (≈-sym (*-assoc k j p))))

∣-resp : ∀ {d p q} → p ≈ₚ q → d ∣ p → d ∣ q
∣-resp e (divides k f) = divides k (≈-trans (≈-sym e) f)

∣-+ : ∀ {d p q} → d ∣ p → d ∣ q → d ∣ p +ₚ q
∣-+ {d} (divides j e) (divides k f) = divides (j +ₚ k) (≈-trans (+-cong e f) (≈-sym (*-distribʳ j k d)))

∣-*ˡ : ∀ {d p} q → d ∣ p → d ∣ q *ₚ p
∣-*ˡ {d} q (divides k e) = divides (q *ₚ k) (≈-trans (*-congʳ q e) (≈-sym (*-assoc q k d)))

∣-*ʳ : ∀ {d p} q → d ∣ p → d ∣ p *ₚ q
∣-*ʳ {d} {p} q h = ∣-resp (*-comm q p) (∣-*ˡ q h)

∣-neg : ∀ {d p} → d ∣ p → d ∣ -ₚ p
∣-neg {d} (divides k e) = divides (-ₚ k) (≈-trans (neg-cong e) (P.solve 2 (λ k d → :- (k :* d) := (:- k) :* d) ≈-refl k d))

∣-· : ∀ {d p} a → d ∣ p → d ∣ a · p
∣-· {d} a (divides k e) = divides (a · k) (≈-trans (·-cong (CommutativeRing.refl Ring) e) (≈-sym (·-* a k d)))

------------------------------------------------------------------------
-- Coprimality.

coprime-divisors : ∀ {a b u v} → Coprime a b → u ∣ a → v ∣ b → Coprime u v
coprime-divisors {a} {b} {u} {v} (bezout-data s t e) (divides j f) (divides k g) = bezout-data (s *ₚ j) (t *ₚ k) (begin
  const 1#                               ≈⟨ e ⟩
  s *ₚ a +ₚ t *ₚ b                       ≈⟨ +-cong (*-congʳ s f) (*-congʳ t g) ⟩
  s *ₚ (j *ₚ u) +ₚ t *ₚ (k *ₚ v)         ≈⟨ ≈-sym (+-cong (*-assoc s j u) (*-assoc t k v)) ⟩
  (s *ₚ j) *ₚ u +ₚ (t *ₚ k) *ₚ v         ∎)

coprime-cong : ∀ {a a′ b b′} → a ≈ₚ a′ → b ≈ₚ b′ → Coprime a b → Coprime a′ b′
coprime-cong e f (bezout-data s t h) = bezout-data s t (≈-trans h (+-cong (*-congʳ s e) (*-congʳ t f)))

-- 1 = s a + t b = (s − t) a + t (a + b).
coprime-sum : ∀ {a b c} → a +ₚ b ≈ₚ c → Coprime a b → Coprime a c
coprime-sum {a} {b} {c} h (bezout-data s t e) = bezout-data (s +ₚ (-ₚ t)) t (begin
  const 1#                               ≈⟨ e ⟩
  s *ₚ a +ₚ t *ₚ b                       ≈⟨ P.solve 4 (λ s t a b → s :* a :+ t :* b := (s :- t) :* a :+ t :* (a :+ b)) ≈-refl s t a b ⟩
  (s +ₚ (-ₚ t)) *ₚ a +ₚ t *ₚ (a +ₚ b)    ≈⟨ +-cong ≈-refl (*-congʳ t h) ⟩
  (s +ₚ (-ₚ t)) *ₚ a +ₚ t *ₚ c           ∎)

-- The converse direction: 1 = s b + t (a + b) = t a + (s + t) b.
coprime-difference : ∀ {a b c} → a +ₚ b ≈ₚ c → Coprime b c → Coprime a b
coprime-difference {a} {b} {c} h (bezout-data s t e) = bezout-data t (s +ₚ t) (begin
  const 1#                               ≈⟨ e ⟩
  s *ₚ b +ₚ t *ₚ c                       ≈⟨ +-cong ≈-refl (*-congʳ t (≈-sym h)) ⟩
  s *ₚ b +ₚ t *ₚ (a +ₚ b)                ≈⟨ P.solve 4 (λ s t a b → s :* b :+ t :* (a :+ b) := t :* a :+ (s :+ t) :* b) ≈-refl s t a b ⟩
  t *ₚ a +ₚ (s +ₚ t) *ₚ b                ∎)

-- Euclid's lemma: c = s a c + t b c.
coprime-cancel : ∀ {a b c} → Coprime a b → a ∣ b *ₚ c → a ∣ c
coprime-cancel {a} {b} {c} (bezout-data s t e) h = ∣-resp (≈-sym (begin
  c                                      ≈⟨ ≈-sym (*-identityˡ c) ⟩
  const 1# *ₚ c                          ≈⟨ *-congˡ c e ⟩
  (s *ₚ a +ₚ t *ₚ b) *ₚ c                ≈⟨ P.solve 5 (λ s a t b c → (s :* a :+ t :* b) :* c := (s :* c) :* a :+ t :* (b :* c)) ≈-refl s a t b c ⟩
  (s *ₚ c) *ₚ a +ₚ t *ₚ (b *ₚ c)         ∎)) (∣-+ (divides (s *ₚ c) ≈-refl) (∣-*ˡ t h))

three-divide : ∀ {u v w z} → Coprime u v → Coprime u w → Coprime v w → u ∣ z → v ∣ z → w ∣ z → (u *ₚ (v *ₚ w)) ∣ z
three-divide uv uw vw hu hv hw = crt-unique (coprime-* uv uw) hu (crt-unique vw hv hw)
