{-# OPTIONS --safe --without-K #-}
-- Fermat's last theorem for polynomials over a discrete field.
--
-- Let n ≥ 3 with n·1 ≠ 0 in F, and aⁿ + bⁿ = cⁿ with a and b coprime in F[X]. Then a, b and c are constants (`fermat`).
-- Zero polynomials count as constants. The characteristic of F is not a hypothesis; n·1 ≠ 0 is needed, since
-- Xᵖ + 1 = (X + 1)ᵖ in characteristic p.
--
-- Proof. If W(aⁿ, bⁿ) ≠ 0, the abc bound with the common divisors aⁿ⁻¹, bⁿ⁻¹, cⁿ⁻¹ of the powers and their derivatives
-- gives n·max(deg a, deg b, deg c) < deg a + deg b + deg c, which is false for n ≥ 3. So W(aⁿ, bⁿ) = 0, and then
-- a′ = b′ = c′ = 0 (`derivatives-vanish`). If j·1 ≠ 0 for all 0 < j ≤ deg, the polynomials are constants. Otherwise let
-- P be least with P·1 = 0. Then a, b, c are polynomials in X^P, and replacing X^P by X gives a solution of smaller
-- degree.
-- References: R. C. Mason, Diophantine Equations over Function Fields, LMS Lecture Note Series 96, Cambridge University
--   Press, 1984; N. Snyder, "An alternate proof of Mason's theorem", Elem. Math. 55 (2000), 93–94.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b) `Polynomial.flt`
--   (Mathlib/NumberTheory/FLT/Polynomial.lean), for nonzero a, b, c.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.Fermat {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Polynomial.Base isField hiding (_+_)
open import Algebra.Polynomial.Congruence isField using (Coprime; coprime-pow; power)
open import Algebra.Polynomial.Contraction isField using (contract; contract-cong; contract-+; contract-power; contract-coprime; coeff-contract; expand-contract)
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
open import Algebra.Polynomial.Derivative isField
open import Algebra.Polynomial.DegreeBound isField using (Below; below; vanish)
open import Algebra.Polynomial.MasonStothers isField _≟_ inverse using (bound)
open import Algebra.Polynomial.VanishingDerivative isField _≟_ inverse
open import Algebra.Polynomial.Wronskian isField
import Algebra.Polynomial.DegreeBound isField as Bound
open Bound.Decidable _≟_ using (degree-below)
open Bound.Decidable.Field _≟_ inverse using (degree-power)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (semiring; zeroʳ) renaming (*-identityʳ to *-idʳᴬ; +-identityʳ to +-idʳᴬ)
open import Algebra.Properties.Semiring.Mult semiring renaming (_×_ to infixr 8 _×ᴺ_) using ()
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣?_) renaming (divides to dividesᴺ)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using ([])
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst₂)

private
  -- The abc bound leaves max < x + y + z, while 3 x, 3 y, 3 z ≤ max.
  impossible : ∀ m x y z → 2 ≤ m →
    suc (suc m ℕ.* x ⊔ suc m ℕ.* y ⊔ suc m ℕ.* z) + (m ℕ.* x + m ℕ.* y + m ℕ.* z) ≤ suc m ℕ.* x + suc m ℕ.* y + suc m ℕ.* z → ⊥
  impossible m x y z 2≤m h = ℕP.<⇒≱ (ℕP.*-monoʳ-< 3 small) (subst₂ _≤_ (expand₃ x y z) (triple M)
      (ℕP.+-mono-≤ (ℕP.+-mono-≤ (large x x≤) (large y y≤)) (large z (ℕP.m≤n⊔m (suc m ℕ.* x ⊔ suc m ℕ.* y) (suc m ℕ.* z)))))
    where
    M = suc m ℕ.* x ⊔ suc m ℕ.* y ⊔ suc m ℕ.* z
    x≤ : suc m ℕ.* x ≤ M
    x≤ = ℕP.≤-trans (ℕP.m≤m⊔n (suc m ℕ.* x) (suc m ℕ.* y)) (ℕP.m≤m⊔n _ (suc m ℕ.* z))
    y≤ : suc m ℕ.* y ≤ M
    y≤ = ℕP.≤-trans (ℕP.m≤n⊔m (suc m ℕ.* x) (suc m ℕ.* y)) (ℕP.m≤m⊔n _ (suc m ℕ.* z))
    large : ∀ t → suc m ℕ.* t ≤ M → 3 ℕ.* t ≤ M
    large t = ℕP.≤-trans (ℕP.*-monoˡ-≤ t (s≤s 2≤m))
    expand₃ : ∀ x y z → 3 ℕ.* x + 3 ℕ.* y + 3 ℕ.* z ≡ 3 ℕ.* (x + y + z)
    expand₃ = solve-∀
    triple : ∀ t → t + t + t ≡ 3 ℕ.* t
    triple = solve-∀
    separate : ∀ m x y z → suc m ℕ.* x + suc m ℕ.* y + suc m ℕ.* z ≡ (x + y + z) + (m ℕ.* x + m ℕ.* y + m ℕ.* z)
    separate = solve-∀
    small : M < x + y + z
    small = ℕP.+-cancelʳ-≤ (m ℕ.* x + m ℕ.* y + m ℕ.* z) (suc M) (x + y + z) (ℕP.≤-trans h (ℕP.≤-reflexive (separate m x y z)))

  power-zero : ∀ {p} m → Zero p → Zero (power p (suc m))
  power-zero {p} m z = zero-* (power p m) z

------------------------------------------------------------------------
-- All derivatives vanish.

derivatives-vanish : ∀ {a b c} m → 2 ≤ m → suc m ×ᴺ 1# ≢ 0# → Coprime a b →
  power a (suc m) +ₚ power b (suc m) ≈ₚ power c (suc m) → Zero (a ′) × Zero (b ′) × Zero (c ′)
derivatives-vanish {a} {b} {c} m 2≤m k≢0 ab sum = roots (W-zero {aⁿ} {bⁿ} coprime wronskian)
  where
  aⁿ = power a (suc m)
  bⁿ = power b (suc m)
  cⁿ = power c (suc m)
  coprime : Coprime aⁿ bⁿ
  coprime = coprime-pow (suc m) (suc m) ab
  roots : Zero (aⁿ ′) × Zero (bⁿ ′) → Zero (a ′) × Zero (b ′) × Zero (c ′)
  roots (za , zb) = deriv-root {a} m k≢0 za , deriv-root {b} m k≢0 zb ,
    deriv-root {c} m k≢0 (≈-trans (deriv-cong (≈-sym sum)) (≈-trans (deriv-+ aⁿ bⁿ) (+-cong za zb)))
  wronskian : Zero (W aⁿ bⁿ)
  wronskian with view (W aⁿ bⁿ) | view a | view b | view c
  ... | zero-poly z | _ | _ | _ = z
  ... | degree _ _ _ | zero-poly z | _ | _ = W-zeroˡ bⁿ (power-zero m z)
  ... | degree _ _ _ | degree _ _ _ | zero-poly z | _ = W-zeroʳ aⁿ (power-zero m z)
  ... | degree _ _ _ | degree _ _ _ | degree _ _ _ | zero-poly z = ≈-trans (≈-sym (W-sumʳ {aⁿ} {bⁿ} {cⁿ} sum)) (W-zeroʳ aⁿ (power-zero m z))
  ... | degree _ E _ | degree x A _ | degree y B _ | degree z C _ = ⊥-elim (impossible m x y z 2≤m
    (bound sum coprime (degree-nonzero E) (degree-power (suc m) A) (degree-power (suc m) B) (degree-power (suc m) C)
      (degree-power m A) (degree-power m B) (degree-power m C)
      (power-∣ a m) (power-∣-deriv a m) (power-∣ b m) (power-∣-deriv b m) (power-∣ c m) (power-∣-deriv c m)))

------------------------------------------------------------------------
-- Descent on a bound N for the degrees.

private
  module Descent (m : ℕ) (2≤m : 2 ≤ m) (k≢0 : suc m ×ᴺ 1# ≢ 0#) where

    -- If no j·1 with 0 < j ≤ N vanishes, a polynomial of degree at most N with derivative 0 is constant.
    constant : ∀ {p N} → (∀ i → i < N → suc i ×ᴺ 1# ≢ 0#) → Below p (suc N) → Zero (p ′) → Below p 1
    constant {p} {N} none B z = below go
      where
      go : ∀ i → 1 ≤ i → coeff p i ≡ 0#
      go (suc j) _ with coeff p (suc j) ≟ 0# | j ℕP.<? N
      ... | yes e | _ = e
      ... | no nz | yes lt = ⊥-elim (none j lt (deriv-zero-coeff {p} z j nz))
      ... | no _ | no ge = vanish B (suc j) (s≤s (ℕP.≮⇒≥ ge))

    -- Contraction by P = r + 2 lowers a positive degree bound.
    contract-below : ∀ {p} r N → Below p (suc (suc N)) → Below (contract (suc r) p) (suc N)
    contract-below {p} r N B = below λ i lt → trans (coeff-contract (suc r) p i) (vanish B _ (bigger i lt))
      where
      bigger : ∀ i → suc N ≤ i → suc (suc N) ≤ i ℕ.* suc (suc r)
      bigger (suc i) (s≤s le) = s≤s (s≤s (ℕP.≤-trans le (ℕP.≤-trans (ℕP.m≤m*n i (suc (suc r))) (ℕP.m≤n+m _ r))))

    -- A polynomial in X^P is constant if its contraction is.
    constant-expand : ∀ {p} r → LeastZero r → Zero (p ′) → Below (contract r p) 1 → Below p 1
    constant-expand {p} r L z B = below go
      where
      go : ∀ i → 1 ≤ i → coeff p i ≡ 0#
      go i 1≤i with suc r ∣? i
      ... | no h = deriv-zero-support {p = p} L z i h
      go i () | yes (dividesᴺ zero refl)
      go i 1≤i | yes (dividesᴺ (suc k) refl) = trans (sym (coeff-contract r p (suc k))) (vanish B (suc k) (s≤s z≤n))

    descend : ∀ N {a b c} → Below a (suc N) → Below b (suc N) → Below c (suc N) → Coprime a b →
      power a (suc m) +ₚ power b (suc m) ≈ₚ power c (suc m) → Below a 1 × Below b 1 × Below c 1
    descend zero A B C _ _ = A , B , C
    descend (suc N) {a} {b} {c} A B C ab sum = step (derivatives-vanish {a} {b} {c} m 2≤m k≢0 ab sum) (search (suc N))
      where
      step : Zero (a ′) × Zero (b ′) × Zero (c ′) → (∀ i → i < suc N → suc i ×ᴺ 1# ≢ 0#) ⊎ ∃ LeastZero → Below a 1 × Below b 1 × Below c 1
      step (za , zb , zc) (inj₁ none) = constant {a} none A za , constant {b} none B zb , constant {c} none C zc
      step _ (inj₂ (zero , L)) = ⊥-elim (k≢0 (trans (sym (*-idʳᴬ (suc m ×ᴺ 1#))) (trans (cong ((suc m ×ᴺ 1#) *_) (trans (sym (+-idʳᴬ 1#)) (vanishes L))) (zeroʳ (suc m ×ᴺ 1#)))))
      step (za , zb , zc) (inj₂ (suc r , L)) = up (descend N (contract-below r N A) (contract-below r N B) (contract-below r N C)
          (contract-coprime (suc r) (expanded a za) (expanded b zb) ab) sum′)
        where
        q = suc r
        expanded = λ p (z : Zero (p ′)) → expand-contract q p (deriv-zero-support {p = p} L z)
        sum′ : power (contract q a) (suc m) +ₚ power (contract q b) (suc m) ≈ₚ power (contract q c) (suc m)
        sum′ = ≈-trans (≈-sym (≈-trans (contract-+ q (power a (suc m)) (power b (suc m)))
            (+-cong (contract-power q (expanded a za) (suc m)) (contract-power q (expanded b zb) (suc m)))))
          (≈-trans (contract-cong q sum) (contract-power q (expanded c zc) (suc m)))
        up : Below (contract q a) 1 × Below (contract q b) 1 × Below (contract q c) 1 → Below a 1 × Below b 1 × Below c 1
        up (A′ , B′ , C′) = constant-expand {a} q L za A′ , constant-expand {b} q L zb B′ , constant-expand {c} q L zc C′

-- `Below p 1` says that every coefficient of p from X on is zero.
fermat : ∀ {a b c} n → 3 ≤ n → n ×ᴺ 1# ≢ 0# → Coprime a b → power a n +ₚ power b n ≈ₚ power c n →
  Below a 1 × Below b 1 × Below c 1
fermat {a} {b} {c} (suc m) (s≤s 2≤m) k≢0 = Descent.descend m 2≤m k≢0 N (up a a≤) (up b b≤) (up c c≤)
  where
  open import Data.List.Base using (length)
  N = length a ⊔ length b ⊔ length c
  a≤ : length a ≤ N
  a≤ = ℕP.≤-trans (ℕP.m≤m⊔n (length a) (length b)) (ℕP.m≤m⊔n _ (length c))
  b≤ : length b ≤ N
  b≤ = ℕP.≤-trans (ℕP.m≤n⊔m (length a) (length b)) (ℕP.m≤m⊔n _ (length c))
  c≤ : length c ≤ N
  c≤ = ℕP.m≤n⊔m (length a ⊔ length b) (length c)
  up : ∀ p → length p ≤ N → Below p (suc N)
  up p le = Bound.below-mono (ℕP.m≤n⇒m≤1+n le) (Bound.below-length p)
