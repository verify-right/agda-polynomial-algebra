{-# OPTIONS --safe --without-K #-}
-- Strict degree bounds.
--
-- `Below p n`: every coefficient of p from X^n on is zero, that is, deg p < n, where the zero polynomial is below every
-- n. Unlike `Degree` it needs no decidable equality and no nonzero coefficient. Bounds of factors add up: deg p ≤ m and
-- deg q < n give deg (p q) < m + n (`below-*`).
-- `Decidable` relates bounds and degrees. `Field` shows that a field has no zero divisors, so deg pⁿ = n · deg p
-- (`degree-power`) and the degree of a divisor is at most the degree of a nonzero multiple (`degree-∣`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Algebra.Polynomial.DegreeBound {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Congruence isRing using (power)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (zeroˡ; zeroʳ; +-identityˡ; +-identityʳ)
  renaming (*-assoc to *-assocᴬ; *-identityʳ to *-idʳᴬ)
import Polynomial.IntegerSolver Ring as R
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using ([]; _∷_; length)
open import Data.Product.Base using (∃; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (DecidableEquality; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)

record Below (p : Poly) (n : ℕ) : Set where
  constructor below
  field vanish : ∀ i → n ≤ i → coeff p i ≡ 0#
open Below public

below-length : ∀ p → Below p (length p)
below-length p = below (go p)
  where
  go : ∀ p i → length p ≤ i → coeff p i ≡ 0#
  go [] i le = refl
  go (a ∷ p) (suc i) (s≤s le) = go p i le

below-mono : ∀ {p n n′} → n ≤ n′ → Below p n → Below p n′
below-mono le B = below λ i le′ → vanish B i (ℕP.≤-trans le le′)

below-cong : ∀ {p q n} → p ≈ₚ q → Below p n → Below q n
below-cong e B = below λ i le → trans (sym (at e i)) (vanish B i le)

below-zero : ∀ {p} → Below p 0 → p ≈ₚ []
below-zero B = coeffs λ i → vanish B i z≤n

private
  -0≡0 : - 0# ≡ 0#
  -0≡0 = R.solve 0 (R.:- R.con (+ 0) R.:= R.con (+ 0)) refl

below-+ : ∀ {p q n} → Below p n → Below q n → Below (p +ₚ q) n
below-+ {p} {q} B C = below λ i le → trans (coeff-+ p q i) (trans (cong₂ _+_ (vanish B i le) (vanish C i le)) (+-identityˡ 0#))

below-neg : ∀ {p n} → Below p n → Below (-ₚ p) n
below-neg {p} B = below λ i le → trans (coeff-neg p i) (trans (cong -_ (vanish B i le)) -0≡0)

-- deg p ≤ m and deg q < n give deg (p q) < m + n.
below-* : ∀ {p q m n} → Below p (suc m) → Below q n → Below (p *ₚ q) (m ℕ.+ n)
below-* {[]} B C = below λ i le → refl
below-* {a ∷ p} {q} {m} {n} B C = below λ i le → trans (coeff-*-cons a p q i)
  (trans (cong₂ _+_ (trans (cong (a *_) (vanish C i (ℕP.≤-trans (ℕP.m≤n+m n m) le))) (zeroʳ a)) (tail m B i le)) (+-identityˡ 0#))
  where
  tail : ∀ m → Below (a ∷ p) (suc m) → ∀ i → m ℕ.+ n ≤ i → coeff (0# ∷ p *ₚ q) i ≡ 0#
  tail m B zero le = refl
  tail zero B (suc i) le = at (zero-* {p} q (coeffs λ j → vanish B (suc j) (s≤s z≤n))) i
  tail (suc m) B (suc i) (s≤s le) = vanish (below-* {p} {q} {m} {n} (below λ j le′ → vanish B (suc j) (s≤s le′)) C) i le

------------------------------------------------------------------------
-- Bounds and degrees.

module Decidable (_≟_ : DecidableEquality A) where
  open import Algebra.Polynomial.Degree isRing _≟_

  degree-below : ∀ {p d} → Degree p d → Below p (suc d)
  degree-below D = below λ i le → above D i le

  below-degree : ∀ {p d n} → Degree p d → Below p n → d < n
  below-degree {d = d} {n} D B with ℕP.<-cmp d n
  ... | tri< lt _ _ = lt
  ... | tri≈ _ refl _ = ⊥-elim (leading D (vanish B d ℕP.≤-refl))
  ... | tri> _ _ gt = ⊥-elim (leading D (vanish B d (ℕP.<⇒≤ gt)))

  -- A polynomial of degree d plus a polynomial below d has degree d.
  degree-+ : ∀ {p r d} → Degree p d → Below r d → Degree (p +ₚ r) d
  degree-+ {p} {r} {d} D B = degree-at lead high
    where
    lead : coeff (p +ₚ r) d ≢ 0#
    lead z = leading D (trans (sym (+-identityʳ _)) (trans (cong (_+_ (coeff p d)) (sym (vanish B d ℕP.≤-refl))) (trans (sym (coeff-+ p r d)) z)))
    high : ∀ n → d < n → coeff (p +ₚ r) n ≡ 0#
    high n lt = trans (coeff-+ p r n) (trans (cong₂ _+_ (above D n lt) (vanish B n (ℕP.<⇒≤ lt))) (+-identityˡ 0#))

  private
    neg-zero : ∀ c → - c ≡ 0# → c ≡ 0#
    neg-zero c h = trans (R.solve 1 (λ c → c R.:= R.:- (R.:- c)) refl c) (trans (cong -_ h) -0≡0)

  degree-neg : ∀ {p d} → Degree p d → Degree (-ₚ p) d
  degree-neg {p} {d} D = degree-at (λ z → leading D (neg-zero _ (trans (sym (coeff-neg p d)) z)))
    (λ n lt → trans (coeff-neg p n) (trans (cong -_ (above D n lt)) -0≡0))

  module Field (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) where

    -- A field has no zero divisors.
    integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
    integral {a} {b} a≢0 b≢0 ab≡0 = a≢0 (trans (sym (*-idʳᴬ a))
      (trans (cong (a *_) (sym (proj₂ (inverse b b≢0))))
        (trans (sym (*-assocᴬ a b b′)) (trans (cong (_* b′) ab≡0) (zeroˡ b′)))))
      where b′ = proj₁ (inverse b b≢0)

    open Domain integral using (degree-*)

    -- A divisor of a nonzero polynomial has at most its degree.
    degree-∣ : ∀ {u p d e} → Degree u d → Degree p e → u ∣ p → d ≤ e
    degree-∣ {u} {p} {d} {e} U D (divides q eq) with view q
    ... | zero-poly z = ⊥-elim (degree-nonzero D (≈-trans eq (zero-* u z)))
    ... | degree k K _ = subst (d ≤_) (degree-unique (degree-cong (≈-sym eq) (degree-* K U)) D) (ℕP.m≤n+m d k)

    -- deg pⁿ = n · deg p. Here 1 ≠ 0 because the leading coefficient of p is not 0.
    degree-power : ∀ {p d} n → Degree p d → Degree (power p n) (n ℕ.* d)
    degree-power {p} {d} zero D = degree-at (λ 1≡0 → leading D (trans (sym (*-idʳᴬ _)) (trans (cong (coeff p d *_) 1≡0) (zeroʳ _))))
      (λ { (suc n) _ → refl })
    degree-power (suc n) D = degree-* D (degree-power n D)
