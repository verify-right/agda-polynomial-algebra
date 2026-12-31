{-# OPTIONS --safe --without-K #-}
-- The common-factor criterion of the resultant, without determinants.
--
-- Over a discrete field, for f ≠ 0 of degree m and any g:
--   * `coprime⊎common`: f and g are coprime, or they have a common divisor of
--     positive degree; `not-both`, `coprime?`;
--   * `coprime⇒invertible`, `invertible⇒coprime`: they are coprime exactly
--     when g is invertible modulo f;
--   * `coprime-cancel`: if they are coprime, f ∣ u·g gives f ∣ u;
--   * `common⇒kernel`: if not, some u with f ∤ u has f ∣ u·g.
-- So multiplication by g on F[X]/(f) is injective exactly when gcd(f, g) is
-- constant. For monic f, Res(f, g) is the determinant of this map, so
-- Res(f, g) = 0 iff gcd(f, g) is nonconstant. The determinant step is not in
-- this library. agda-linear-algebra `Matrix.Resultant` defines Res(f, g) and
-- proves Res(f, g·g′) = Res(f, g)·Res(f, g′).
-- `common-root`: a common root excludes coprimality.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §8, Proposition 8.1 and Corollary 8.4.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `Polynomial.resultant_eq_zero_iff`
--   (Mathlib/RingTheory/Polynomial/Resultant/Basic.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.ResultantCriterion {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isField _≟_ as Deg
open import Algebra.Polynomial.Euclid isField _≟_ inverse
open import Algebra.Polynomial.Congruence isField
open import Algebra.Polynomial.MonogenicField isField _≟_ inverse using (integral; coprime; divides?)
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_; :-_; _:-_)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n) renaming (_+_ to _ℕ+_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
private
  open module DD = Deg.Domain integral using (degree-*)
  module F = CommutativeRing Ring

-- A common divisor of positive degree.
record CommonDivisor (a b : Poly) : Set where
  constructor common
  field
    divisor : Poly
    deg-1   : ℕ
    degree-divisor : Degree divisor (suc deg-1)
    divides-left  : divisor ∣ a
    divides-right : divisor ∣ b

Invertible : Poly → Poly → Set
Invertible f g = Σ Poly λ u → u *ₚ g ≈[ f ] const 1#

coprime⇒invertible : ∀ {f g} → Coprime f g → Invertible f g
coprime⇒invertible {f} {g} C = Coprime.s C′ , inverse-mod C′
  where
  C′ : Coprime g f
  C′ = bezout-data (Coprime.t C) (Coprime.s C) (≈-trans (Coprime.bezout C) (+-comm (Coprime.s C *ₚ f) (Coprime.t C *ₚ g)))

invertible⇒coprime : ∀ {f g} → Invertible f g → Coprime f g
invertible⇒coprime {f} {g} (s , mod (divides c e)) = bezout-data (-ₚ c) s (≈-sym (begin
  (-ₚ c) *ₚ f +ₚ s *ₚ g
    ≈⟨ P.solve 5 (λ c f s g o → (:- c) :* f :+ s :* g := ((s :* g :- o) :- c :* f) :+ o) ≈-refl c f s g (const 1#) ⟩
  ((s *ₚ g +ₚ (-ₚ const 1#)) +ₚ (-ₚ (c *ₚ f))) +ₚ const 1#
    ≈⟨ +-cong (+-cong e ≈-refl) ≈-refl ⟩
  ((c *ₚ f) +ₚ (-ₚ (c *ₚ f))) +ₚ const 1#
    ≈⟨ +-cong (sub-self (c *ₚ f)) ≈-refl ⟩
  const 1# ∎))

coprime-cancel : ∀ {f g u} → Coprime f g → f ∣ u *ₚ g → f ∣ u
coprime-cancel {f} {g} {u} (bezout-data s t e) (divides k ek) = divides (s *ₚ u +ₚ t *ₚ k) (begin
  u                                    ≈⟨ ≈-sym (*-identityˡ u) ⟩
  const 1# *ₚ u                        ≈⟨ *-congˡ u e ⟩
  (s *ₚ f +ₚ t *ₚ g) *ₚ u              ≈⟨ P.solve 5 (λ s f t g u → (s :* f :+ t :* g) :* u := s :* u :* f :+ t :* (u :* g)) ≈-refl s f t g u ⟩
  s *ₚ u *ₚ f +ₚ t *ₚ (u *ₚ g)         ≈⟨ +-cong ≈-refl (*-congʳ t ek) ⟩
  s *ₚ u *ₚ f +ₚ t *ₚ (k *ₚ f)         ≈⟨ P.solve 5 (λ s u t k f → s :* u :* f :+ t :* (k :* f) := (s :* u :+ t :* k) :* f) ≈-refl s u t k f ⟩
  (s *ₚ u +ₚ t *ₚ k) *ₚ f              ∎)

private
  one-degree : Degree (const 1#) 0
  one-degree = degree-at 1≢0 λ { (suc n) _ → refl }

-- A common divisor of positive degree of coprime polynomials would divide 1.
not-both : ∀ {f g} → Coprime f g → CommonDivisor f g → ⊥
not-both {f} {g} (bezout-data s t e) (common d k D (divides a ea) (divides b eb)) = go (view w)
  where
  w = s *ₚ a +ₚ t *ₚ b
  one : const 1# ≈ₚ w *ₚ d
  one = begin
    const 1#                     ≈⟨ e ⟩
    s *ₚ f +ₚ t *ₚ g             ≈⟨ +-cong (*-congʳ s ea) (*-congʳ t eb) ⟩
    s *ₚ (a *ₚ d) +ₚ t *ₚ (b *ₚ d) ≈⟨ P.solve 5 (λ s a t b d → s :* (a :* d) :+ t :* (b :* d) := (s :* a :+ t :* b) :* d) ≈-refl s a t b d ⟩
    w *ₚ d                       ∎
  go : View w → ⊥
  go (zero-poly z) = degree-nonzero one-degree (≈-trans one (zero-* d z))
  go (degree j J _) = ℕP.0≢1+n (sym (trans (sym (ℕP.+-suc j k))
    (degree-unique (degree-cong (≈-sym one) (degree-* J D)) one-degree)))

coprime⊎common : ∀ {f g m} → Degree f m → Coprime f g ⊎ CommonDivisor f g
coprime⊎common {f} {g} F = decide (view (GCD.g G))
  where
  G = gcd f g
  decide : View (GCD.g G) → Coprime f g ⊎ CommonDivisor f g
  decide (zero-poly z) = ⊥-elim (degree-nonzero F (≈-trans (_∣_.equation (GCD.left G))
    (≈-trans (*-congʳ u z) (*-zeroʳ u))))
    where u = _∣_.quotient (GCD.left G)
  decide (degree zero E _) = inj₁ (coprime G E)
  decide (degree (suc k) E _) = inj₂ (common (GCD.g G) k E (GCD.left G) (GCD.right G))

coprime? : ∀ {f g m} → Degree f m → Dec (Coprime f g)
coprime? {f} {g} F with coprime⊎common {f} {g} F
... | inj₁ C = yes C
... | inj₂ D = no λ C → not-both C D

common⇒kernel : ∀ {f g m} → Degree f m → CommonDivisor f g →
  Σ Poly λ u → ¬ (f ∣ u) × f ∣ u *ₚ g
common⇒kernel {f} {g} {m} F (common d k D (divides a ea) (divides b eb)) = a , not-divides , times
  where
  times : f ∣ a *ₚ g
  times = divides b (begin
    a *ₚ g           ≈⟨ *-congʳ a eb ⟩
    a *ₚ (b *ₚ d)    ≈⟨ P.solve 3 (λ a b d → a :* (b :* d) := b :* (a :* d)) ≈-refl a b d ⟩
    b *ₚ (a *ₚ d)    ≈⟨ *-congʳ b (≈-sym ea) ⟩
    b *ₚ f           ∎)
  not-divides : ¬ (f ∣ a)
  not-divides (divides c ec) with view a
  ... | zero-poly z = degree-nonzero F (≈-trans ea (zero-* d z))
  ... | degree i I _ with view c
  ...   | zero-poly zc = degree-nonzero I (≈-trans ec (zero-* f zc))
  ...   | degree j J _ = ℕP.<-irrefl refl (ℕP.<-≤-trans i<m m≤i)
    where
    m≡ : m ≡ i ℕ+ suc k
    m≡ = degree-unique F (degree-cong (≈-sym ea) (degree-* I D))
    i≡ : i ≡ j ℕ+ m
    i≡ = degree-unique I (degree-cong (≈-sym ec) (degree-* J F))
    i<m : i < m
    i<m = subst (i <_) (sym (trans m≡ (ℕP.+-suc i k))) (s≤s (ℕP.m≤m+n i k))
    m≤i : m ≤ i
    m≤i = subst (m ≤_) (sym i≡) (ℕP.m≤n+m m j)

common-root : ∀ {f g} r → eval f r ≡ 0# → eval g r ≡ 0# → ¬ Coprime f g
common-root {f} {g} r zf zg (bezout-data s t e) = 1≢0 (trans (sym one) (trans (eval-cong r e) zero-value))
  where
  one : eval (const 1#) r ≡ 1#
  one = trans (cong (1# +_) (F.zeroʳ r)) (F.+-identityʳ 1#)
  zero-value : eval (s *ₚ f +ₚ t *ₚ g) r ≡ 0#
  zero-value = trans (eval-+ (s *ₚ f) (t *ₚ g) r)
    (trans (cong₂ _+_ (trans (eval-* s f r) (trans (cong (eval s r *_) zf) (F.zeroʳ _)))
                      (trans (eval-* t g r) (trans (cong (eval t r *_) zg) (F.zeroʳ _))))
      (F.+-identityʳ 0#))
