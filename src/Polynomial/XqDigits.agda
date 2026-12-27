{-# OPTIONS --safe --without-K #-}
-- Digits in base X^q: the substitution Y ↦ X^q is injective on polynomials in Y with X-degrees below q.
--
-- Setting. R is a commutative ring. R[X] is `Polynomial.ListRing R` and R[X][Y] is `Polynomial.ListRing` of the ring
-- R[X]: a polynomial in Y is a list of coefficients Pⱼ ∈ R[X], lowest degree first, equal up to ≈ₚ (so
-- trailing zeros are irrelevant).
--
-- Exported interface.
--   Xq q                     the polynomial X^q ∈ R[X]
--   subst q P                P(X, X^q) ∈ R[X], for P ∈ R[X][Y]; it is `Y.eval P (Xq q)`
--   Below q P                every coefficient Pⱼ has X-degree < q: coeff (Pⱼ) i ≈ 0 for i ≥ q
--   Below-mono               m ≤ q → Below m P → Below q P
--   subst-cong, subst-+, subst-*, subst-const, subst-X
--                            subst q is a ring homomorphism R[X][Y] → R[X] with a ↦ a (a ∈ R[X]) and Y ↦ X^q
--   lift f                   f ∈ R[X] regarded as a polynomial in Y with constant coefficients: map const f
--   digit                    coeff (subst q P) (j·q + r) ≈ coeff (Pⱼ) r when r < q and Below q P
--   digits-unique            Below q P₁ → Below q P₂ → subst q P₁ ≈ₚ subst q P₂ → P₁ ≈ₚ P₂   (in R[X][Y])
--
-- Proof. P(X, X^q) = Σⱼ Pⱼ·X^(jq). When deg Pⱼ < q the summand Pⱼ·X^(jq) occupies the coefficients jq … jq + q − 1,
-- so the ranges are disjoint and coefficient jq + r of the sum is the r-th coefficient of Pⱼ (`digit`).
-- The statement is the base-X^q digit uniqueness, as in Lean `eq_of_eval_X_pow_eq`
-- (google-deepmind/formal-papers, PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean, rev a83cc06f); there it is
-- proved over a field. Here no assumption on R is needed. Cf. W. M. Schmidt, Equations over Finite Fields, Ch. I.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.XqDigits {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.List.Base using (_∷_; []; map)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Relation.Binary.PropositionalEquality as ≡
import Polynomial.ListRing R as X
import Polynomial.ListRing X.polyRing as Y
private module R = CommutativeRing R

------------------------------------------------------------------------
-- X^q and the substitution.

-- Shift the coefficients by q places.
shiftⁿ : ℕ → X.Poly → X.Poly
shiftⁿ zero p = p
shiftⁿ (suc q) p = R.0# ∷ shiftⁿ q p

Xq : ℕ → X.Poly
Xq zero = X.const R.1#
Xq (suc q) = R.0# ∷ Xq q

subst : ℕ → Y.Poly → X.Poly
subst q P = Y.eval P (Xq q)

lift : X.Poly → Y.Poly
lift = map X.const

Xq-* : ∀ q E → Xq q X.*ₚ E X.≈ₚ shiftⁿ q E
Xq-* zero E = X.*-identityˡ E
Xq-* (suc q) E = X.≈-trans (X.shift-* (Xq q) E) (X.cons-cong R.refl (Xq-* q E))

------------------------------------------------------------------------
-- subst q is a ring homomorphism R[X][Y] → R[X].

subst-cong : ∀ {q P Q} → P Y.≈ₚ Q → subst q P X.≈ₚ subst q Q
subst-cong {q} e = Y.eval-cong (Xq q) e

subst-+ : ∀ q P Q → subst q (P Y.+ₚ Q) X.≈ₚ subst q P X.+ₚ subst q Q
subst-+ q P Q = Y.eval-+ P Q (Xq q)

subst-* : ∀ q P Q → subst q (P Y.*ₚ Q) X.≈ₚ subst q P X.*ₚ subst q Q
subst-* q P Q = Y.eval-* P Q (Xq q)

subst-const : ∀ q a → subst q (Y.const a) X.≈ₚ a
subst-const q a = Y.eval-const a (Xq q)

-- subst q Y = X^q, where Y = [] ∷ const 1 ∷ [] is the variable of R[X][Y].
subst-X : ∀ q → subst q Y.X X.≈ₚ Xq q
subst-X q = X.≈-trans (X.+-cong {[]} X.≈-refl (X.*-cong {Xq q} X.≈-refl step)) (X.≈-trans (X.+-comm [] _) (X.≈-trans (X.+-identityʳₚ _) (X.*-identityʳ (Xq q))))
  where
  step : (X.const R.1# X.+ₚ (Xq q X.*ₚ [])) X.≈ₚ X.const R.1#
  step = X.≈-trans (X.+-cong {X.const R.1#} X.≈-refl (X.*-zeroʳ (Xq q))) (X.+-identityʳₚ _)

------------------------------------------------------------------------
-- Digits.

-- Every coefficient of P ∈ R[X][Y] has X-degree below q.
Below : ℕ → Y.Poly → Set ℓ
Below q P = ∀ j i → q ≤ i → X.coeff (Y.coeff P j) i R.≈ R.0#

Below-mono : ∀ {m q P} → m ≤ q → Below m P → Below q P
Below-mono m≤q b j i q≤i = b j i (NP.≤-trans m≤q q≤i)

Below-tail : ∀ {q a P} → Below q (a ∷ P) → Below q P
Below-tail b j = b (suc j)

coeff-shiftⁿ-low : ∀ q E n → n < q → X.coeff (shiftⁿ q E) n R.≈ R.0#
coeff-shiftⁿ-low (suc q) E zero _ = R.refl
coeff-shiftⁿ-low (suc q) E (suc n) (ℕ.s≤s n<q) = coeff-shiftⁿ-low q E n n<q

coeff-shiftⁿ-high : ∀ q E n → X.coeff (shiftⁿ q E) (q + n) R.≈ X.coeff E n
coeff-shiftⁿ-high zero E n = R.refl
coeff-shiftⁿ-high (suc q) E n = coeff-shiftⁿ-high q E n

-- The coefficient of Xq q · E at q + n is that of E at n; below q it is zero.
coeff-Xq-low : ∀ q E n → n < q → X.coeff (Xq q X.*ₚ E) n R.≈ R.0#
coeff-Xq-low q E n n<q = R.trans (X.at (Xq-* q E) n) (coeff-shiftⁿ-low q E n n<q)

coeff-Xq-high : ∀ q E n → X.coeff (Xq q X.*ₚ E) (q + n) R.≈ X.coeff E n
coeff-Xq-high q E n = R.trans (X.at (Xq-* q E) (q + n)) (coeff-shiftⁿ-high q E n)

-- Coefficient jq + r of P(X, X^q) is the r-th coefficient of Pⱼ, for r < q.
digit : ∀ q P j r → r < q → Below q P → X.coeff (subst q P) (j * q + r) R.≈ X.coeff (Y.coeff P j) r
digit q [] j r r<q b = R.refl
digit q (a ∷ P) zero r r<q b =
  R.trans (X.coeff-+ a (Xq q X.*ₚ subst q P) r)
  (R.trans (R.+-cong R.refl (coeff-Xq-low q (subst q P) r r<q)) (R.+-identityʳ _))
digit q (a ∷ P) (suc j) r r<q b =
  R.trans (X.coeff-+ a (Xq q X.*ₚ subst q P) idx)
  (R.trans (R.+-cong (b zero idx q≤idx) R.refl)
  (R.trans (R.+-identityˡ _)
  (R.trans (≡-coeff (Xq q X.*ₚ subst q P) assoc)
  (R.trans (coeff-Xq-high q (subst q P) (j * q + r))
           (digit q P j r r<q (Below-tail {q} {a} b))))))
  where
  idx : ℕ
  idx = suc j * q + r
  assoc : idx ≡.≡ q + (j * q + r)
  assoc = NP.+-assoc q (j * q) r
  q≤idx : q ≤ idx
  q≤idx = NP.≤-trans (NP.m≤m+n q (j * q)) (NP.m≤m+n (q + j * q) r)
  ≡-coeff : ∀ E {m n} → m ≡.≡ n → X.coeff E m R.≈ X.coeff E n
  ≡-coeff E ≡.refl = R.refl

-- Digit uniqueness.
digits-unique : ∀ {q P₁ P₂} → Below q P₁ → Below q P₂ → subst q P₁ X.≈ₚ subst q P₂ → P₁ Y.≈ₚ P₂
digits-unique {q} {P₁} {P₂} b₁ b₂ e = Y.coeffs λ j → X.coeffs λ r → go j r (NP.≤-<-connex q r)
  where
  go : ∀ j r → q ≤ r ⊎ r < q → X.coeff (Y.coeff P₁ j) r R.≈ X.coeff (Y.coeff P₂ j) r
  go j r (inj₁ q≤r) = R.trans (b₁ j r q≤r) (R.sym (b₂ j r q≤r))
  go j r (inj₂ r<q) = R.trans (R.sym (digit q P₁ j r r<q b₁))
    (R.trans (X.at e (j * q + r)) (digit q P₂ j r r<q b₂))
