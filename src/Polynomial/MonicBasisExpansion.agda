{-# OPTIONS --safe --without-K #-}
-- A sequence b₀, b₁, … of monic polynomials with deg bᵈ = d is a basis of the polynomials of degree < D, and the
-- coefficient of bᵈ in p vanishes when d ≥ n for every bound n with Lt n p ("p has degree < n").
-- Proof by induction on D: peel the top coefficient c_D = coeff p D, and expand p − c_D·b_D, which has degree < D.
-- Over any commutative ring, no division.
-- Used to expand monomials in the mixed-radix basis (`Polynomial.MixedRadixBasis`).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MonicBasisExpansion {κ ℓ} (R : CommutativeRing κ ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (plus)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Polynomial.UnitNodeInterpolation R using (Lt-cong)
open import Polynomial.MixedRadixBasis R using (Monic)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_)
import Level
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([])
open import Data.Integer.Base using (+_)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as ≡
import Polynomial.IntegerSolver R as RS
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open CommutativeRing R using (Carrier; _+_; _*_; -_; 0#; 1#; _≈_; refl; sym; trans; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_; :-_)

-- Σ_{d < D} c d · b d.
lincomb : ℕ → (ℕ → Carrier) → (ℕ → Poly) → Poly
lincomb zero c b = []
lincomb (suc D) c b = lincomb D c b +ₚ c D · b D

lincomb-cong : ∀ D {c c′ : ℕ → Carrier} (b : ℕ → Poly) → (∀ d → d < D → c d ≈ c′ d) → lincomb D c b ≈ₚ lincomb D c′ b
lincomb-cong zero b e = ≈-refl
lincomb-cong (suc D) b e = +-cong (lincomb-cong D b (λ d lt → e d (NP.m<n⇒m<1+n lt))) (·-cong (e D (NP.n<1+n D)) ≈-refl)

choose : ∀ {A : Set} → Dec A → Carrier → Carrier → Carrier
choose (yes _) x y = x
choose (no _) x y = y

choose-yes : ∀ {A : Set} (d : Dec A) {x y} → A → choose d x y ≈ x
choose-yes (yes _) _ = refl
choose-yes (no ¬a) a = ⊥-elim (¬a a)

choose-no : ∀ {A : Set} (d : Dec A) {x y} → (A → ⊥) → choose d x y ≈ y
choose-no (yes a) ¬a = ⊥-elim (¬a a)
choose-no (no _) _ = refl

-- The expansion.
Expansion : (ℕ → Poly) → ℕ → Poly → Set (κ Level.⊔ ℓ)
Expansion b D p = Σ (ℕ → Carrier) λ c → p ≈ₚ lincomb D c b × ∀ n → Lt n p → ∀ d → n ≤ d → d < D → c d ≈ 0#

expand : ∀ (b : ℕ → Poly) → (∀ d → Monic d (b d)) → ∀ D p → Lt D p → Expansion b D p
expand b mon zero p lt = (λ _ → 0#) , coeffs (λ i → lt i ℕ.z≤n) , λ n _ d _ ()
expand b mon (suc D) p lt = step (expand b mon D q ltq)
  where
  t = coeff p D
  bD = b D
  q = p +ₚ (- t) · bD
  coeff-q : ∀ i → coeff q i ≈ coeff p i + (- t) * coeff bD i
  coeff-q i = trans (coeff-+ p ((- t) · bD) i) (+ᴿ-cong refl (coeff-· (- t) bD i))
  ≡-coeff : ∀ {i} → D ≡.≡ i → coeff p i ≈ t
  ≡-coeff ≡.refl = refl
  ≡-top : ∀ {i} → D ≡.≡ i → coeff bD i ≈ 1#
  ≡-top ≡.refl = Monic.top (mon D)
  neg-zero : t ≈ 0# → - t ≈ 0#
  neg-zero t0 = trans (sym (+-identityˡ (- t))) (trans (+ᴿ-cong (sym t0) refl) (CommutativeRing.-‿inverseʳ R t))
  ltq : Lt D q
  ltq i D≤i with NP.<-cmp D i
  ... | tri≈ _ eq _ = trans (coeff-q i) (trans (+ᴿ-cong (≡-coeff eq) (*ᴿ-cong refl (≡-top eq))) (RS.solve 1 (λ t → t RS.:+ (RS.:- t) RS.:* RS.con (+ 1) RS.:= RS.con (+ 0)) refl t))
  ... | tri< a _ _ = trans (coeff-q i) (trans (+ᴿ-cong (lt i a) (trans (*ᴿ-cong refl (Monic.below (mon D) i a)) (zeroʳ _))) (+-identityˡ 0#))
  ... | tri> _ _ b′ = ⊥-elim (NP.≤⇒≯ D≤i b′)
  step : Expansion b D q → Expansion b (suc D) p
  step (c′ , eq , sup) = c , eqp , supp
    where
    c : ℕ → Carrier
    c d = choose (d NP.≟ D) t (c′ d)
    c-D : c D ≈ t
    c-D = choose-yes (D NP.≟ D) ≡.refl
    c-lt : ∀ d → d < D → c d ≈ c′ d
    c-lt d lt = choose-no (d NP.≟ D) (NP.<⇒≢ lt)
    identity : ∀ i → (coeff p i + (- t) * coeff bD i) + t * coeff bD i ≈ coeff p i
    identity i = RS.solve 3 (λ x y z → (x RS.:+ (RS.:- y) RS.:* z) RS.:+ y RS.:* z RS.:= x) refl (coeff p i) t (coeff bD i)
    back : p ≈ₚ q +ₚ t · bD
    back = coeffs λ i → trans (sym (identity i)) (sym (trans (coeff-+ q (t · bD) i) (+ᴿ-cong (coeff-q i) (coeff-· t bD i))))
    eqp : p ≈ₚ lincomb (suc D) c b
    eqp = ≈-trans back (≈-trans (+-cong eq ≈-refl) (+-cong (≈-sym (lincomb-cong D b c-lt)) (·-cong (sym c-D) ≈-refl)))
    supp : ∀ n → Lt n p → ∀ d → n ≤ d → d < suc D → c d ≈ 0#
    supp n ln d n≤d d<D′ = by (d NP.≟ D)
      where
      by : Dec (d ≡.≡ D) → c d ≈ 0#
      by (yes e) = trans (choose-yes (d NP.≟ D) e) (ln D (≡.subst (n ≤_) e n≤d))
      by (no ne) = trans (c-lt d (NP.≤∧≢⇒< (NP.≤-pred d<D′) ne)) (sup n lnq d n≤d (NP.≤∧≢⇒< (NP.≤-pred d<D′) ne))
        where
        t0 : t ≈ 0#
        t0 = ln D (NP.≤-trans n≤d (NP.≤-pred d<D′))
        lnq : Lt n q
        lnq i n≤i = trans (coeff-q i) (trans (+ᴿ-cong (ln i n≤i) (*ᴿ-cong (neg-zero t0) refl)) (trans (+ᴿ-cong refl (zeroˡ _)) (+-identityˡ 0#)))

------------------------------------------------------------------------
-- Taylor coefficients of a linear combination.

-- Σ_{d < D} f d.
sumN : ℕ → (ℕ → Carrier) → Carrier
sumN zero f = 0#
sumN (suc D) f = sumN D f + f D

sumN-cong : ∀ D {f g : ℕ → Carrier} → (∀ d → d < D → f d ≈ g d) → sumN D f ≈ sumN D g
sumN-cong zero e = refl
sumN-cong (suc D) e = +ᴿ-cong (sumN-cong D (λ d lt → e d (NP.m<n⇒m<1+n lt))) (e D (NP.n<1+n D))

open import Polynomial.ListTaylor R using (taylor; compose-+; compose-·; compose-zero)

taylor-lincomb : ∀ a D (c : ℕ → Carrier) (b : ℕ → Poly) j →
  coeff (taylor a (lincomb D c b)) j ≈ sumN D (λ d → c d * coeff (taylor a (b d)) j)
taylor-lincomb a zero c b j = refl
taylor-lincomb a (suc D) c b j = trans (at (compose-+ (lincomb D c b) (c D · b D) (plus a)) j)
  (trans (coeff-+ (taylor a (lincomb D c b)) (taylor a (c D · b D)) j)
    (+ᴿ-cong (taylor-lincomb a D c b j) (trans (at (compose-· (c D) (b D) (plus a)) j) (coeff-· (c D) (taylor a (b D)) j))))
