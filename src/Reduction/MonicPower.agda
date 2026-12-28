{-# OPTIONS --safe --without-K #-}
-- Monic products and powers in R[X], and the lower-coefficient form used by `Reduction.Univariate`.
--   * `Monic-mul`: monic of degree m times monic of degree n is monic of degree m + n;
--   * `Monic-pow`: G monic of degree d ⇒ G^r monic of degree r·d;
--   * `lower D P`: the first D coefficients; `lower-monic`: for P monic of degree D, monic (lower D P) = P.
-- So G^r is a valid divisor for `Reduction.UnivariateIdeal` with h = lower (r·d) (G^r).
-- `Monic` is `Polynomial.MixedRadixBasis.Monic` (degree exactly n, leading coefficient 1); no inverses are used.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.MonicPower {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; 1#; refl; sym; trans; zeroʳ; zeroˡ)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; +-identityʳ to +ᴿ-identityʳ; *-identityˡ to *ᴿ-identityˡ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base using (Vec; tabulate; toList)
open import Data.Fin.Base using (toℕ)
open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (pow)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Polynomial.UnitNodeInterpolation R using (Lt-+; Lt-·; Lt-cong; Lt-mono)
open import Polynomial.MixedRadixBasis R using (Monic; _,_; Monic-cong; Monic-deg; Monic-one)
open import Reduction.MonicSemantics R using (monic)
open Monic

Monic-+Lt : ∀ {D P Q} → Monic D P → Lt D Q → Monic D (P +ₚ Q)
Monic-+Lt {D} {P} {Q} (lp , one) lq =
  Lt-+ {p = P} {q = Q} lp (Lt-mono {p = Q} (NP.n≤1+n D) lq) , trans (coeff-+ P Q D) (trans (+ᴿ-cong one (lq D NP.≤-refl)) (+ᴿ-identityʳ 1#))

private
  shift-lt : ∀ {n p} → Lt n p → Lt (suc n) (0# ∷ p)
  shift-lt lt zero ()
  shift-lt lt (suc k) (s≤s le) = lt k le

  tail-monic : ∀ {m a p} → Monic (suc m) (a ∷ p) → Monic m p
  tail-monic (lt , one) = (λ i le → lt (suc i) (s≤s le)) , one

  empty-monic : ∀ {m} n → Monic m [] → Monic n []
  empty-monic n (_ , one) = (λ _ _ → refl) , one

Monic-mul : ∀ m {p} → Monic m p → ∀ {n q} → Monic n q → Monic (m ℕ.+ n) (p *ₚ q)
Monic-mul m {[]} mp {n} mq = empty-monic (m ℕ.+ n) mp
Monic-mul zero {a ∷ p} (lt , a≈1) {n} {q} (lq , q1) =
  Monic-+Lt {P = a · q} {Q = 0# ∷ p *ₚ q} aq (λ i le → trans (at (zero-* q p≈[] ′) i) refl)
  where
  p≈[] : p ≈ₚ []
  p≈[] = coeffs λ i → lt (suc i) (s≤s z≤n)
  _′ : p *ₚ q ≈ₚ [] → (0# ∷ p *ₚ q) ≈ₚ []
  e ′ = coeffs λ { zero → refl ; (suc i) → at e i }
  aq : Monic n (a · q)
  aq = Lt-· a {p = q} lq , trans (coeff-· a q n) (trans (*ᴿ-cong a≈1 q1) (*ᴿ-identityˡ 1#))
Monic-mul (suc m) {a ∷ p} mp {n} {q} mq@(lq , _) =
  Monic-cong (+-comm (0# ∷ p *ₚ q) (a · q)) (Monic-+Lt {P = 0# ∷ p *ₚ q} {Q = a · q} shifted (Lt-mono {p = a · q} (s≤s (NP.m≤n+m n m)) (Lt-· a {p = q} lq)))
  where
  ih = Monic-mul m (tail-monic mp) mq
  shifted : Monic (suc (m ℕ.+ n)) (0# ∷ p *ₚ q)
  shifted = shift-lt (below ih) , top ih

Monic-pow : ∀ {d g} → Monic d g → ∀ r → Monic (r ℕ.* d) (pow g r)
Monic-pow mg zero = Monic-one
Monic-pow {d} mg (suc r) = Monic-mul d mg (Monic-pow mg r)

lower : ∀ D → Poly → Vec Carrier D
lower D P = tabulate (λ i → coeff P (toℕ i))

lower-monic : ∀ D {P} → Monic D P → monic (lower D P) ≈ₚ P
lower-monic zero {P} (lt , one) = coeffs λ { zero → sym one ; (suc i) → sym (lt (suc i) (s≤s z≤n)) }
lower-monic (suc D) {[]} (_ , one) = coeffs λ i → trans (collapse _) (sym (collapse _))
  where
  open CommutativeRing R using () renaming (*-identityʳ to *ᴿ-identityʳ)
  collapse : ∀ x → x ≈ 0#
  collapse x = trans (sym (*ᴿ-identityʳ x)) (trans (*ᴿ-cong refl (sym one)) (zeroʳ x))
lower-monic (suc D) {a ∷ p} (lt , one) = cons-cong refl (lower-monic D ((λ i le → lt (suc i) (s≤s le)) , one))
