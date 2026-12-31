{-# OPTIONS --safe --without-K #-}
-- Gauss's identity for monic irreducible polynomials over a finite field.
--
-- Let I_d be the number of monic irreducible polynomials of degree d. Writing each monic f of degree n
-- as a product of monic irreducibles and counting pairs (P, j) with P^j dividing f gives
-- n q^n = Σ_{d,j} d·I_d·q^(n - jd). Strong induction on n then gives Σ_{d | n} d·I_d = q^n.

open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (¬_)

module Algebra.Polynomial.MonicGauss {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {q : ℕ} (to : A → Fin q) (from : Fin q → A)
  (from-to : ∀ a → from (to a) ≡ a)
  (to-from : ∀ i → to (from i) ≡ i)
  where

open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃; Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _≤_; z≤n; s≤s)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Base as Fin
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Function.Base using (_∘_)
import Data.Nat.Properties as ℕP
import Data.Fin.Properties as FinP
open import Algebra.Properties.Monoid.Sum ℕP.+-0-monoid using (sum)
open import Algebra.FinSumSupport ℕP.+-0-monoid using (sum-single; sum-zeros)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid
  using (∑-comm; sum-cong-≗; ∑-distrib-+)

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isField _≟_ as Deg
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
open import Algebra.Polynomial.MonicCount isField _≟_ inverse
open import Algebra.Polynomial.MonicFactor isField _≟_ inverse nontrivial
open Search to from from-to
open import Algebra.Polynomial.MonicMultiples isField _≟_ inverse nontrivial to from from-to to-from
open import Algebra.Polynomial.MonicPower isField _≟_ inverse nontrivial to from from-to
open import Algebra.Polynomial.MonicIrreducible isField _≟_ inverse nontrivial to from from-to to-from
open import Algebra.Polynomial.MonicDivisorSum isField _≟_ inverse nontrivial to from from-to to-from

------------------------------------------------------------------------
-- Finite sums in ℕ.

-- A constant multiple moves out of a sum.
sum-mul : ∀ {n} (c : ℕ) (f : Fin n → ℕ) → sum (λ i → c ℕ.* f i) ≡ c ℕ.* sum f
sum-mul {zero} c f = sym (ℕP.*-zeroʳ c)
sum-mul {suc n} c f = trans (cong (c ℕ.* f Fin.zero ℕ.+_) (sum-mul c (f ∘ Fin.suc)))
  (sym (ℕP.*-distribˡ-+ c (f Fin.zero) (sum (f ∘ Fin.suc))))

-- Summing a constant.
sum-const : ∀ n c → sum (λ (_ : Fin n) → c) ≡ n ℕ.* c
sum-const zero c = refl
sum-const (suc n) c = cong (c ℕ.+_) (sum-const n c)

------------------------------------------------------------------------
-- Divisibility by (monicAt (suc e) i)^(suc j) on the monic polynomials.

Wd : (e : ℕ) → Fin (q ^ suc e) → ℕ → Poly → ℕ
Wd e i j f = ind (MF.divides? (pow (monicAt (suc e) i) (suc j)) f (monic-degree (pow-monic (monicAt-of (suc e) i) (suc j))))

-- For an irreducible P = monicAt (suc e) i, the number of exponents j < n with P^(j+1) | f is cnt_P(L).
Wd-cnt : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → ∀ n f L → f ≈ₚ prodL L → cntE e i L ≤ n →
  sum (λ (j : Fin n) → Wd e i (toℕ j) f) ≡ cntE e i L
Wd-cnt e i I n f L eqf le = trans (sum-cong (λ (j : Fin n) → Wd e i (toℕ j) f)
    (λ (j : Fin n) → ind (ℕP._≤?_ (suc (toℕ j)) (cntE e i L))) (λ j → ind-cong _ _ (to-cnt j) (from-cnt j)))
  (count-le n (cntE e i L) le)
  where
  module M = Multiplicity I (monicAt-of (suc e) i) (decE e i)
  to-cnt : ∀ j → pow (monicAt (suc e) i) (suc (toℕ j)) ∣ f → suc (toℕ j) ≤ cntE e i L
  to-cnt j d = proj₁ (M.pow-divides L (suc (toℕ j))) (∣-resp eqf d)
  from-cnt : ∀ j → suc (toℕ j) ≤ cntE e i L → pow (monicAt (suc e) i) (suc (toℕ j)) ∣ f
  from-cnt j l = ∣-resp (≈-sym eqf) (proj₂ (M.pow-divides L (suc (toℕ j))) l)
