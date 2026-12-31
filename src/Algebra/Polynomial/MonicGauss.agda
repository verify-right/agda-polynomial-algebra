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
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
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

------------------------------------------------------------------------
-- Per-polynomial identity: for a monic f with factorisation L, the weighted count
-- Σ_{e,i,j} irrI(e,i)·(e+1)·[P_{e,i}^(j+1) | f] equals the degree of f.

irrI-01 : ∀ e i → irrI e i ≡ 0 ⊎ irrI e i ≡ 1
irrI-01 e i with search (monicAt (suc e) i) e
... | yes _ = inj₁ refl
... | no _ = inj₂ refl

irrI-zero : ∀ e i → ¬ MF.Irreducible (monicAt (suc e) i) e → irrI e i ≡ 0
irrI-zero e i ¬I with irrI-01 e i
... | inj₁ z = z
... | inj₂ o = ⊥-elim (¬I (irrInd-irr e i o))

-- The weight of the pair (P_{e,i}, j) for f.
wt : (e : ℕ) → Fin (q ^ suc e) → ℕ → Poly → ℕ
wt e i j f = irrI e i ℕ.* (suc e ℕ.* Wd e i j f)

-- c ≤ c·(e+1).
≤-mul-suc : ∀ c e → c ≤ c ℕ.* suc e
≤-mul-suc c e = subst (c ≤_) (sym (ℕP.*-suc c e)) (ℕP.m≤m+n c (c ℕ.* e))

-- Inner sum over the exponents j, for one class (e, i) of irreducibles.
inner : ∀ N {f} (L : List MonicIrr) → f ≈ₚ prodL L → listDeg L ≤ N →
  ∀ e (i : Fin (q ^ suc e)) →
  sum (λ (j : Fin N) → wt e i (toℕ j) f) ≡ irrI e i ℕ.* (suc e ℕ.* cntE e i L)
inner N {f} L eqf le e i with irrI-01 e i
... | inj₁ z = trans (sum-zero-ℕ (λ (j : Fin N) → wt e i (toℕ j) f)
                       (λ j → trans (cong (λ t → t ℕ.* (suc e ℕ.* Wd e i (toℕ j) f)) z) refl))
                     (sym (trans (cong (λ t → t ℕ.* (suc e ℕ.* cntE e i L)) z) refl))
... | inj₂ o = trans (sum-cong (λ (j : Fin N) → wt e i (toℕ j) f)
                  (λ (j : Fin N) → suc e ℕ.* Wd e i (toℕ j) f)
                  (λ j → trans (cong (λ t → t ℕ.* (suc e ℕ.* Wd e i (toℕ j) f)) o) (ℕP.*-identityˡ (suc e ℕ.* Wd e i (toℕ j) f))))
         (trans (sum-mul (suc e) (λ (j : Fin N) → Wd e i (toℕ j) f))
           (trans (cong (suc e ℕ.*_) (Wd-cnt e i I N f L eqf cle))
                  (sym (trans (cong (λ t → t ℕ.* (suc e ℕ.* cntE e i L)) o) (ℕP.*-identityˡ (suc e ℕ.* cntE e i L))))))
  where
  I = irrInd-irr e i o
  cle : cntE e i L ≤ N
  cle = ℕP.≤-trans (≤-mul-suc (cntE e i L) e) (ℕP.≤-trans (cntE-bound e i I L) le)

per-f : ∀ N {f} (L : List MonicIrr) → f ≈ₚ prodL L → listDeg L ≤ N →
  sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
     wt (toℕ e) i (toℕ j) f)))
  ≡ listDeg L
per-f N {f} L eqf le = trans (sum-cong (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
      sum (λ (j : Fin N) → wt (toℕ e) i (toℕ j) f)))
    (λ (e : Fin N) → UL (toℕ e) L)
    (λ e → sum-cong (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → wt (toℕ e) i (toℕ j) f))
        (λ i → irrI (toℕ e) i ℕ.* (suc (toℕ e) ℕ.* cntE (toℕ e) i L))
        (λ i → inner N L eqf le (toℕ e) i)))
  (UL-sum L N le)

------------------------------------------------------------------------
-- Counting monic polynomials of degree n divisible by P^(j+1), with deg P = suc e.

-- W n k = #{monic f of degree n : a fixed monic polynomial of degree k divides f}, for k ≤ n or 0.
W : ℕ → ℕ → ℕ
W n k = ind (ℕP._≤?_ k n) ℕ.* (q ^ (n ℕ.∸ k))

ind-zero : ∀ {Q : Set} (d : Dec Q) → ¬ Q → ind d ≡ 0
ind-zero (yes p) ¬p = ⊥-elim (¬p p)
ind-zero (no _) _ = refl

-- A monic polynomial of degree n has no divisor of degree k > n.
not-divides-high : ∀ {g k} (G : MonicOf g k) (n : ℕ) (i : Fin (q ^ n)) → n ℕ.< k → ¬ (g ∣ monicAt n i)
not-divides-high {g} {k} G n i lt (divides h eq) with quot-degree {f = monicAt n i} {h = h} {g = g} {m = n} {e = k} eq (monic-degree (monicAt-of n i)) (monic-degree G)
... | j , _ , eqn = ℕP.<⇒≱ lt (subst (λ x → k ℕ.≤ x) eqn (ℕP.m≤n+m k j))

count-zero : ∀ {g k} (G : MonicOf g k) (n : ℕ) → n ℕ.< k →
  sum (λ (i : Fin (q ^ n)) → ind (MF.divides? g (monicAt n i) (monic-degree G))) ≡ 0
count-zero {g} {k} G n lt = sum-zero-ℕ _ (λ i → ind-zero (MF.divides? g (monicAt n i) (monic-degree G))
  (not-divides-high G n i lt))

W-yes : ∀ n k → k ℕ.≤ n → W n k ≡ q ^ (n ℕ.∸ k)
W-yes n k le = trans (cong (λ t → t ℕ.* (q ^ (n ℕ.∸ k))) (ind-true (ℕP._≤?_ k n) le)) (ℕP.*-identityˡ _)

W-zero : ∀ n k → ¬ (k ℕ.≤ n) → W n k ≡ 0
W-zero n k ¬le = trans (cong (λ t → t ℕ.* (q ^ (n ℕ.∸ k))) (ind-zero (ℕP._≤?_ k n) ¬le)) (ℕP.*-zeroˡ (q ^ (n ℕ.∸ k)))

-- The case split on the decision is a separate function, so that the goal is not abstracted.
count-Wd-by : ∀ n e (i : Fin (q ^ suc e)) (j : ℕ) (d : Dec ((suc j) ℕ.* (suc e) ℕ.≤ n)) →
  sum (λ (f : Fin (q ^ n)) → Wd e i j (monicAt n f)) ≡ W n ((suc j) ℕ.* (suc e))
count-Wd-by n e i j (yes le) = trans (count-multiples (pow-monic (monicAt-of (suc e) i) (suc j)) n le) (sym (W-yes n _ le))
count-Wd-by n e i j (no ¬le) = trans (count-zero (pow-monic (monicAt-of (suc e) i) (suc j)) n (ℕP.≰⇒> ¬le)) (sym (W-zero n _ ¬le))

count-Wd : ∀ n e (i : Fin (q ^ suc e)) (j : ℕ) →
  sum (λ (f : Fin (q ^ n)) → Wd e i j (monicAt n f)) ≡ W n ((suc j) ℕ.* (suc e))
count-Wd n e i j = count-Wd-by n e i j (ℕP._≤?_ ((suc j) ℕ.* (suc e)) n)

------------------------------------------------------------------------
-- Double count: Σ_{e<N} Σ_i Σ_{j<N} irrI·(e+1)·W n ((j+1)(e+1)) = n·q^n for n ≤ N.

-- The factorisation identity holds for every monic polynomial of degree n.
per-monic : ∀ N n → n ≤ N → (f : Fin (q ^ n)) →
  sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
     wt (toℕ e) i (toℕ j) (monicAt n f)))) ≡ n
per-monic N n le f with factor (monicAt-of n f)
... | L , eqf = trans (per-f N L eqf (subst (λ x → x ℕ.≤ N) (sym listD) le)) listD
  where
  listD : listDeg L ≡ n
  listD = degree-unique (degree-cong (≈-sym eqf) (prodL-deg L)) (monic-degree (monicAt-of n f))

-- The weight of one pair (e, i, j), summed over monic polynomials of degree n.
wt-sum : ∀ n N (e : Fin N) (i : Fin (q ^ suc (toℕ e))) (j : Fin N) →
  sum (λ (f : Fin (q ^ n)) → wt (toℕ e) i (toℕ j) (monicAt n f))
  ≡ irrI (toℕ e) i ℕ.* (suc (toℕ e) ℕ.* W n ((suc (toℕ j)) ℕ.* (suc (toℕ e))))
wt-sum n N e i j = trans (sum-mul (irrI (toℕ e) i) (λ (f : Fin (q ^ n)) → suc (toℕ e) ℕ.* Wd (toℕ e) i (toℕ j) (monicAt n f)))
  (cong (irrI (toℕ e) i ℕ.*_) (trans (sum-mul (suc (toℕ e)) (λ (f : Fin (q ^ n)) → Wd (toℕ e) i (toℕ j) (monicAt n f)))
    (cong (suc (toℕ e) ℕ.*_) (count-Wd n (toℕ e) i (toℕ j)))))

-- Exchanging the order of the summations over monic polynomials and over pairs.
FN : ℕ → ℕ → ℕ
FN N n = sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
     irrI (toℕ e) i ℕ.* (suc (toℕ e) ℕ.* W n ((suc (toℕ j)) ℕ.* (suc (toℕ e)))))))

-- Interchange of two finite sums in ℕ.
exch : ∀ {m k} (f : Fin m → Fin k → ℕ) → sum (λ i → sum (λ j → f i j)) ≡ sum (λ j → sum (λ i → f i j))
exch f = ∑-comm f

FN-eq : ∀ N n → n ≤ N → FN N n ≡ n ℕ.* q ^ n
FN-eq N n le = trans step0 (trans step1 (trans step2 (trans step3 (trans step4 step5))))
  where
  Xw : (e : Fin N) → Fin (q ^ suc (toℕ e)) → Fin N → Fin (q ^ n) → ℕ
  Xw e i j f = wt (toℕ e) i (toℕ j) (monicAt n f)
  step0 : FN N n ≡ sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
             sum (λ (f : Fin (q ^ n)) → Xw e i j f))))
  step0 = sum-cong _ _ (λ e → sum-cong _ _ (λ i → sum-cong _ _ (λ j → sym (wt-sum n N e i j))))
  step1 : sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
             sum (λ (f : Fin (q ^ n)) → Xw e i j f))))
          ≡ sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (f : Fin (q ^ n)) →
             sum (λ (j : Fin N) → Xw e i j f))))
  step1 = sum-cong _ _ (λ e → sum-cong _ _ (λ i → exch (λ (j : Fin N) (f : Fin (q ^ n)) → Xw e i j f)))
  step2 : sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (f : Fin (q ^ n)) →
             sum (λ (j : Fin N) → Xw e i j f))))
          ≡ sum (λ (e : Fin N) → sum (λ (f : Fin (q ^ n)) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
             sum (λ (j : Fin N) → Xw e i j f))))
  step2 = sum-cong _ _ (λ e → exch (λ (i : Fin (q ^ suc (toℕ e))) (f : Fin (q ^ n)) →
             sum (λ (j : Fin N) → Xw e i j f)))
  step3 : sum (λ (e : Fin N) → sum (λ (f : Fin (q ^ n)) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
             sum (λ (j : Fin N) → Xw e i j f))))
          ≡ sum (λ (f : Fin (q ^ n)) → sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
             sum (λ (j : Fin N) → Xw e i j f))))
  step3 = exch (λ (e : Fin N) (f : Fin (q ^ n)) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
             sum (λ (j : Fin N) → Xw e i j f)))
  step4 : sum (λ (f : Fin (q ^ n)) → sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
             sum (λ (j : Fin N) → Xw e i j f))))
          ≡ sum (λ (f : Fin (q ^ n)) → n)
  step4 = sum-cong _ _ (λ f → per-monic N n le f)
  step5 : sum (λ (f : Fin (q ^ n)) → n) ≡ n ℕ.* q ^ n
  step5 = trans (sum-const (q ^ n) n) (ℕP.*-comm (q ^ n) n)
