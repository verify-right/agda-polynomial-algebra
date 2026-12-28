{-# OPTIONS --safe --without-K #-}
-- Two facts about the polynomial ring R[X] over a commutative ring R used to specialise integer identities:
--   * `ev0` (the constant term) is a ring homomorphism R[X] → R;
--   * X − a′ is regular in R[X]: (X − a′)·x ≈ (X − a′)·y implies x ≈ y.
-- Regularity: if (X − a′)·p = 0 and the coefficients of p from index n vanish, then those from n − 1 vanish, since the
-- coefficient of (X − a′)·p at index k+1 is p_k − a′ p_{k+1}.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.PolynomialShift {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (minus)
open import Polynomial.UnitNodeVanishing R using (Lt; coeff-length; coeff-minus)
open import Polynomial.MkHom using (module MkHom)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n; _≤_)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Nullary using (yes; no)
open import Data.List.Base using (List; []; _∷_; length)
open CommutativeRing R using (Carrier; _+_; _*_; -_; 0#; 1#; _≈_; refl; sym; trans; +-identityʳ; +-identityˡ; zeroˡ; zeroʳ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_; :-_)

-- The constant term.
ev0 : Poly → Carrier
ev0 = hd

ev0-+ : ∀ p q → ev0 (p +ₚ q) ≈ ev0 p + ev0 q
ev0-+ p q = coeff-+ p q 0

ev0-* : ∀ p q → ev0 (p *ₚ q) ≈ ev0 p * ev0 q
ev0-* [] q = sym (zeroˡ _)
ev0-* (a ∷ p) q = trans (coeff-*-cons a p q 0) (trans (+-identityʳ _) refl)

ev0-cong : ∀ {p q} → p ≈ₚ q → ev0 p ≈ ev0 q
ev0-cong e = at e 0

ev0-1 : ev0 (const 1#) ≈ 1#
ev0-1 = refl

private module H = MkHom polyRing R ev0 ev0-cong ev0-+ ev0-* ev0-1

ev0-hom : IsRingHomomorphism (CommutativeRing.rawRing polyRing) (CommutativeRing.rawRing R) ev0
ev0-hom = H.isRingHom

-- Regularity of X − a′.
kill : ∀ a′ n p → Lt n p → p *ₚ minus a′ ≈ₚ [] → p ≈ₚ []
kill a′ zero p lt e = coeffs λ i → lt i z≤n
kill a′ (suc n) p lt e = kill a′ n p lt′ e
  where
  top : coeff p n ≈ 0#
  top = trans (sym (+ᴿ-identityˡ′ _)) (trans (+ᴿ-cong (sym (trans (*ᴿ-cong refl (lt (suc n) NP.≤-refl)) (zeroʳ _))) refl)
    (trans (sym (coeff-minus p a′ n)) (at e (suc n))))
    where +ᴿ-identityˡ′ = +-identityˡ
  lt′ : Lt n p
  lt′ i n≤i with n NP.≟ i
  ... | yes ≡.refl = top
  ... | no n≢i = lt i (NP.≤∧≢⇒< n≤i n≢i)

private
  module PR = CommutativeRing polyRing

regular-minus : ∀ a′ {x y} → minus a′ *ₚ x ≈ₚ minus a′ *ₚ y → x ≈ₚ y
regular-minus a′ {x} {y} e = PR.trans (PR.sym step3) (PR.trans (PR.+-cong zero-p PR.refl) (PR.+-identityˡ y))
  where
  m = minus a′
  p = x +ₚ (-ₚ y)
  step1 : p *ₚ m ≈ₚ (m *ₚ x) +ₚ (-ₚ (m *ₚ y))
  step1 = P.solve 3 (λ x y m → (x :+ :- y) :* m := m :* x :+ :- (m :* y)) ≈-refl x y m
  step2 : p *ₚ m ≈ₚ []
  step2 = PR.trans step1 (PR.trans (PR.+-cong e PR.refl) (PR.-‿inverseʳ (m *ₚ y)))
  zero-p : p ≈ₚ []
  zero-p = kill a′ (length p) p (λ i l → coeff-length p i l) step2
  step3 : (p +ₚ y) ≈ₚ x
  step3 = P.solve 2 (λ x y → (x :+ :- y) :+ y := x) ≈-refl x y
