{-# OPTIONS --safe --without-K #-}
-- Sum of root multiplicities at unit-separated points, over any commutative
-- ring with 1 ≠ 0.
--
-- If (X − aᵢ)^mᵢ ∣ f at unit-separated points a₁, …, a_r and f has degree d
-- (some coefficient d is nonzero, all above vanish), then
--     m₁ + … + m_r ≤ d                                    (`multiplicity-bound`).
-- Proof: Π (X − aᵢ)^mᵢ ∣ f (`Algebra.Polynomial.Coprime.product-divides`),
-- say f = q·P. P is monic of degree Σ mᵢ, and multiplying by a monic
-- polynomial adds degrees without cancelling in a domain (`degree-monic`):
-- the leading coefficient of q·P is that of q. Hence d = deg q + Σ mᵢ.
-- Over a domain this is `Algebra.Polynomial.Roots.Domain.multiplicity-bound`
-- with distinct points; here the ring need not be a domain.
-- Independent derivation.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.MultiplicityBound {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Degree isRing _≟_ using (Degree; degree-at; leading; above; degree-cong; degree-nonzero; degree-unique; shift; unshift; constant-degree; View; view; zero-poly; degree)
open import Algebra.Polynomial.Coprime isRing
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityˡ; +-identityʳ; zeroˡ; zeroʳ)
  renaming (*-identityˡ to *-idˡ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

private
  -- A polynomial of degree n plus one of degree below n has degree n.
  degree-+ : ∀ {p r d} → Degree p d → (∀ i → d ≤ i → coeff r i ≡ 0#) → Degree (p +ₚ r) d
  degree-+ {p} {r} {d} D B = degree-at lead high
    where
    lead : coeff (p +ₚ r) d ≢ 0#
    lead z = leading D (trans (sym (+-identityʳ _)) (trans (cong (λ t → coeff p d + t) (sym (B d ℕP.≤-refl))) (trans (sym (coeff-+ p r d)) z)))
    high : ∀ n → d < n → coeff (p +ₚ r) n ≡ 0#
    high n lt = trans (coeff-+ p r n) (trans (cong₂ _+_ (above D n lt) (B n (ℕP.<⇒≤ lt))) (+-identityˡ 0#))

-- Multiplying g by a monic p adds the degrees and keeps the leading coefficient.
degree-monic : ∀ {g d} p {e} → Degree g d → Degree p e → coeff p e ≡ 𝟙 → Degree (p *ₚ g) (e ℕ.+ d) × (coeff (p *ₚ g) (e ℕ.+ d) ≡ coeff g d)
degree-monic [] Dg Dp one = ⊥-elim′ (leading Dp refl)
  where ⊥-elim′ : ∀ {X : Set} → _ → X
        ⊥-elim′ ()
degree-monic {g} {d} (c ∷ p′) {zero} Dg Dp one = degree-cong eq Dg , sym (at eq d)
  where
  z : p′ ≈ₚ []
  z = constant-degree Dp
  eq : g ≈ₚ (c ∷ p′) *ₚ g
  eq = coeffs λ n → trans (sym (trans (cong (λ t → t * coeff g n) one) (*-idˡ _)))
    (sym (trans (coeff-+ (c · g) (0# ∷ p′ *ₚ g) n) (trans (cong₂ _+_ (coeff-· c g n) (zero-coeff n)) (trans (cong (λ t → c * coeff g n + t) refl) (+-identityʳ _)))))
    where
    zero-coeff : ∀ n → coeff (0# ∷ p′ *ₚ g) n ≡ 0#
    zero-coeff zero = refl
    zero-coeff (suc n) = at (zero-* g z) n
degree-monic {g} {d} (c ∷ p′) {suc e} Dg Dp one =
  degree-cong (+-comm (0# ∷ p′ *ₚ g) (c · g)) (degree-+ {r = c · g} (shift (proj₁ IH)) small) ,
  trans (coeff-+ (c · g) (0# ∷ p′ *ₚ g) (suc (e ℕ.+ d))) (trans (cong₂ _+_ (small (suc (e ℕ.+ d)) ℕP.≤-refl) (proj₂ IH)) (+-identityˡ _))
  where
  IH : Degree (p′ *ₚ g) (e ℕ.+ d) × (coeff (p′ *ₚ g) (e ℕ.+ d) ≡ coeff g d)
  IH = degree-monic p′ Dg (unshift Dp) one
  small : ∀ i → suc (e ℕ.+ d) ≤ i → coeff (c · g) i ≡ 0#
  small i le = trans (coeff-· c g i) (trans (cong (c *_) (above Dg i (ℕP.≤-trans (s≤s (ℕP.m≤n+m d e)) le))) (zeroʳ c))

------------------------------------------------------------------------
-- The factors are monic

lin-degree : ∀ a → Degree (lin a) 1 × (coeff (lin a) 1 ≡ 𝟙)
lin-degree a = degree-at 1≢0 (λ { zero () ; (suc zero) (s≤s ()) ; (suc (suc n)) _ → refl }) , refl

pow-degree : ∀ a m → Degree (pow (lin a) m) m × (coeff (pow (lin a) m) m ≡ 𝟙)
pow-degree a zero = degree-at 1≢0 (λ { (suc n) _ → refl }) , refl
pow-degree a (suc m) =
  let D , one = pow-degree a m
      DP , eqc = degree-monic (lin a) D (proj₁ (lin-degree a)) (proj₂ (lin-degree a))
  in DP , trans eqc one

total : Roots → ℕ
total [] = 0
total ((a , m) ∷ rs) = m ℕ.+ total rs

factors-degree : ∀ rs → Degree (factors rs) (total rs) × (coeff (factors rs) (total rs) ≡ 𝟙)
factors-degree [] = degree-at 1≢0 (λ { (suc n) _ → refl }) , refl
factors-degree ((a , m) ∷ rs) =
  let D , one = factors-degree rs
      DP , eqc = degree-monic (pow (lin a) m) D (proj₁ (pow-degree a m)) (proj₂ (pow-degree a m))
  in DP , trans eqc one

-- The bound.
multiplicity-bound : ∀ {f d} rs → Degree f d → AllPairs UnitSep rs → Divide f rs → total rs ≤ d
multiplicity-bound {f} rs Df seps divs with product-divides rs seps divs
... | divides q eq with view q
...   | zero-poly z = ⊥-elim (degree-nonzero Df (≈-trans eq (≈-trans (zero-* (factors rs) z) ≈-refl)))
...   | degree e Dq _ = ℕP.≤-trans (ℕP.m≤m+n (total rs) e)
        (ℕP.≤-reflexive (degree-unique (degree-cong (≈-sym (≈-trans eq (*-comm q (factors rs)))) (proj₁ (degree-monic (factors rs) Dq (proj₁ (factors-degree rs)) (proj₂ (factors-degree rs))))) Df))
