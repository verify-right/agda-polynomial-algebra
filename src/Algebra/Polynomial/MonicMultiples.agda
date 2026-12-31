{-# OPTIONS --safe --without-K #-}

-- Counting the monic polynomials of degree n that a fixed monic polynomial g divides.
--
-- Let M = q^m. Multiplication by g maps the monic polynomials of degree m injectively into the
-- monic polynomials of degree k+m, and the image is the set of multiples of g. Writing the count as
-- a sum of indicators and exchanging the two finite sums gives q^m.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃; _,_)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (¬_)

module Algebra.Polynomial.MonicMultiples {A : Set}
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
open import Data.Product.Base using (∃; _,_)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (¬_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; z≤n; s≤s; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Function.Base using (_∘_)
import Data.Nat.Properties as ℕP
import Data.Fin.Properties as FinP
import Data.Vec.Base as Vec
open import Data.Vec.Base using (Vec)
open import Algebra.Properties.Monoid.Sum ℕP.+-0-monoid using (sum)
open import Algebra.FinSumSupport ℕP.+-0-monoid using (sum-single; sum-zeros)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid
  using (∑-comm; sum-cong-≗)
open import Algebra.Bundles using (CommutativeRing)

open import Algebra.Polynomial.Base isField
open CommutativeRing Ring using () renaming (*-identityʳ to *-1ʳ)
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isField _≟_ as Deg
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
open import Algebra.Polynomial.MonicCount isField _≟_ inverse
open import Algebra.Polynomial.MonicFactor isField _≟_ inverse nontrivial
open Search to from from-to
import Algebra.VecCount as VC
import Algebra.Polynomial.Euclid isField _≟_ inverse as E

------------------------------------------------------------------------
-- Indicators of decidable propositions as natural numbers.

ind : ∀ {Q : Set} → Dec Q → ℕ
ind (yes _) = 1
ind (no _) = 0

ind-yes : ∀ {N} (x : Fin N) → ind (x FinP.≟ x) ≡ 1
ind-yes x with x FinP.≟ x
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e refl)

ind-eq : ∀ {N} {x y : Fin N} → x ≡ y → ind (x FinP.≟ y) ≡ 1
ind-eq refl = ind-yes _

ind-no : ∀ {N} {x y : Fin N} → ¬ (x ≡ y) → ind (x FinP.≟ y) ≡ 0
ind-no {x = x} {y = y} ne with x FinP.≟ y
... | yes e = ⊥-elim (ne e)
... | no _ = refl

-- Sum of ones over Fin n.
sum-ones : ∀ n → sum (λ (_ : Fin n) → 1) ≡ n
sum-ones zero = refl
sum-ones (suc n) = cong suc (sum-ones n)

------------------------------------------------------------------------
-- Monic polynomials of degree e, indexed by Fin (q ^ e).

map-to-from : ∀ {n} (w : Vec (Fin q) n) → Vec.map to (Vec.map from w) ≡ w
map-to-from Vec.[] = refl
map-to-from (i Vec.∷ w) = cong₂ Vec._∷_ (to-from i) (map-to-from w)

monicAt-of : ∀ e i → MonicOf (monicAt e i) e
monicAt-of e i = monic-of (Vec.map from (VC.decode q e i))

index-monicAt : ∀ e i → index to from from-to to-from (monicAt-of e i) ≡ i
index-monicAt e i = trans (cong VC.encode (trans (cong (Vec.map to) (lowVec-coeff (Vec.map from (VC.decode q e i))))
    (map-to-from (VC.decode q e i))))
  (VC.encode-decode e i)

ft-vec : ∀ {j} (v : Vec A j) → Vec.map from (Vec.map to v) ≡ v
ft-vec Vec.[] = refl
ft-vec (a Vec.∷ v) = cong₂ Vec._∷_ (from-to a) (ft-vec v)

-- The monic polynomial with the index of a monic polynomial H is H.
monicAt-index : ∀ n {H} (M : MonicOf H n) → monicAt n (index to from from-to to-from M) ≈ₚ H
monicAt-index n {H} M = ≈-trans (≡⇒≈ e) (≈-sym (represent M))
  where
  e : monicAt n (index to from from-to to-from M) ≡ E.monic (rep M)
  e = cong E.monic (trans (cong (Vec.map from) (VC.decode-encode (Vec.map to (rep M)))) (ft-vec (rep M)))

------------------------------------------------------------------------
-- Multiples of a monic polynomial g of degree k among the monic polynomials of degree k+m.

module Core {g : Poly} {k : ℕ} (G : MonicOf g k) (m : ℕ) where

  nzg : ¬ Zero g
  nzg = degree-nonzero (monic-degree G)

  -- The index of g·H, where H runs over the monic polynomials of degree m.
  φ : Fin (q ^ m) → Fin (q ^ (k ℕ.+ m))
  φ h = index to from from-to to-from (monic-* G (monicAt-of m h))

  -- φ is injective, since multiplication by g is cancellative.
  φ-inj : ∀ {h h′} → φ h ≡ φ h′ → h ≡ h′
  φ-inj {h} {h′} eq = trans (sym (index-monicAt m h))
    (trans (index-respects to from from-to to-from (monicAt-of m h) (monicAt-of m h′)
      (Deg.Domain.cancel MF.integral g nzg (index-injective to from from-to to-from
        (monic-* G (monicAt-of m h)) (monic-* G (monicAt-of m h′)) eq))) (index-monicAt m h′))

  -- Each target i has the indicator of "g divides monicAt i" equal to the number of h with φ h = i.
  step-yes′ : ∀ (i : Fin (q ^ (k ℕ.+ m))) (H : Poly) → monicAt (k ℕ.+ m) i ≈ₚ H *ₚ g →
    (j : ℕ) → Degree H j → j ℕ.+ k ≡ k ℕ.+ m → 1 ≡ sum (λ h → ind (φ h FinP.≟ i))
  step-yes′ i H eq j DH jk = sym (trans (sum-single (λ h → ind (φ h FinP.≟ i)) h0 off) (ind-eq hφ))
    where
    jm : j ≡ m
    jm = ℕP.+-cancelʳ-≡ k j m (trans jk (ℕP.+-comm k m))
    DH′ : Degree H m
    DH′ = subst (λ x → Degree H x) jm DH
    c1 : coeff H m * coeff g k ≡ 1#
    c1 = trans (sym (top-* DH′ (monic-degree G))) (trans (cong (λ n → coeff (H *ₚ g) n) (ℕP.+-comm m k))
      (trans (sym (at eq (k ℕ.+ m))) (MonicOf.top (monicAt-of (k ℕ.+ m) i))))
    topH : coeff H m ≡ 1#
    topH = trans (sym (*-1ʳ (coeff H m))) (trans (cong (coeff H m *_) (sym (MonicOf.top G))) c1)
    MH : MonicOf H m
    MH = record { top = topH ; above = Degree.above DH′ }
    h0 : Fin (q ^ m)
    h0 = index to from from-to to-from MH
    hφ : φ h0 ≡ i
    hφ = trans (index-respects to from from-to to-from (monic-* G (monicAt-of m h0)) (monicAt-of (k ℕ.+ m) i)
      (≈-trans (*-congʳ g (monicAt-index m MH)) (≈-trans (*-comm g H) (≈-sym eq))))
      (index-monicAt (k ℕ.+ m) i)
    off : ∀ h → h ≢ h0 → ind (φ h FinP.≟ i) ≡ 0
    off h ne = ind-no (λ e → ne (φ-inj (trans e (sym hφ))))

  step-yes : ∀ (i : Fin (q ^ (k ℕ.+ m))) (H : Poly) → monicAt (k ℕ.+ m) i ≈ₚ H *ₚ g →
    1 ≡ sum (λ h → ind (φ h FinP.≟ i))
  step-yes i H eq with quot-degree eq (monic-degree (monicAt-of (k ℕ.+ m) i)) (monic-degree G)
  ... | (j , DH , jk) = step-yes′ i H eq j DH jk

  step-no : ∀ (i : Fin (q ^ (k ℕ.+ m))) → ¬ (g ∣ monicAt (k ℕ.+ m) i) → sum (λ h → ind (φ h FinP.≟ i)) ≡ 0
  step-no i ¬d = sum-zeros (λ h → ind (φ h FinP.≟ i)) (λ h → ind-no (λ e → ¬d (divides-of h e)))
    where
    divides-of : ∀ h → φ h ≡ i → g ∣ monicAt (k ℕ.+ m) i
    divides-of h e = divides (monicAt m h) (≈-trans (≈-sym (index-injective to from from-to to-from
      (monic-* G (monicAt-of m h)) (monicAt-of (k ℕ.+ m) i) (trans e (sym (index-monicAt (k ℕ.+ m) i)))))
      (*-comm g (monicAt m h)))

  -- The number of h with φ h = i is 1 for each h, so summing over h gives q^m.
  sum-one : ∀ h → sum (λ i → ind (φ h FinP.≟ i)) ≡ 1
  sum-one h = trans (sum-single (λ i → ind (φ h FinP.≟ i)) (φ h) off) (ind-yes (φ h))
    where
    off : ∀ j → j ≢ φ h → ind (φ h FinP.≟ j) ≡ 0
    off j ne = ind-no (λ e → ne (sym e))

  count : sum (λ i → ind (MF.divides? g (monicAt (k ℕ.+ m) i) (monic-degree G))) ≡ q ^ m
  count = trans (sum-cong-≗ step) (trans (∑-comm (λ i h → ind (φ h FinP.≟ i)))
    (trans (sum-cong-≗ sum-one) (sum-ones (q ^ m))))
    where
    step : ∀ i → ind (MF.divides? g (monicAt (k ℕ.+ m) i) (monic-degree G)) ≡ sum (λ h → ind (φ h FinP.≟ i))
    step i with MF.divides? g (monicAt (k ℕ.+ m) i) (monic-degree G)
    ... | yes (divides H eq) = step-yes i H eq
    ... | no ¬d = sym (step-no i ¬d)

-- Number of monic polynomials of degree n divisible by a monic polynomial of degree k ≤ n.
count-multiples : ∀ {g k} (G : MonicOf g k) (n : ℕ) → k ≤ n →
  sum (λ (i : Fin (q ^ n)) → ind (MF.divides? g (monicAt n i) (monic-degree G))) ≡ q ^ (n ∸ k)
count-multiples {g} {k} G n le = subst (λ x → sum (λ (i : Fin (q ^ x)) → ind (MF.divides? g (monicAt x i) (monic-degree G)))
    ≡ q ^ (x ∸ k)) eq base
  where
  m : ℕ
  m = n ∸ k
  eq : k ℕ.+ m ≡ n
  eq = ℕP.m+[n∸m]≡n le
  open Core G m
  base : sum (λ (i : Fin (q ^ (k ℕ.+ m))) → ind (MF.divides? g (monicAt (k ℕ.+ m) i) (monic-degree G))) ≡ q ^ (k ℕ.+ m ∸ k)
  base = trans count (cong (q ^_) (sym (ℕP.m+n∸m≡n k m)))
