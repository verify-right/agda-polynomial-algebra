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
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Data.List.Base using (List; []; _∷_)
open import Function.Base using (_∘_)
import Data.Nat.Properties as ℕP
import Data.Fin.Properties as FinP
import Data.Nat.Divisibility as DivN
open import Data.Fin.Base using (inject₁)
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

------------------------------------------------------------------------
-- Recursion in n: FN N (suc n) = q·FN N n + G N (suc n), where G N m counts the pairs with (j+1)(e+1) = m.

-- k < suc n gives k ≤ n.
≤-of-< : ∀ {k n} → k ℕ.< suc n → k ℕ.≤ n
≤-of-< {zero} _ = z≤n
≤-of-< {suc k} (s≤s le) = le

W-step-lt : ∀ n k → k ℕ.≤ n → ind (ℕP._≟_ k (suc n)) ≡ 0 →
  W (suc n) k ≡ q ℕ.* W n k ℕ.+ ind (ℕP._≟_ k (suc n))
W-step-lt n k kn δ0 = trans (W-yes (suc n) k (ℕP.≤-trans kn (ℕP.n≤1+n n)))
  (trans (cong (q ^_) (ℕP.∸-suc kn))
  (trans (cong (q ℕ.*_) (sym (W-yes n k kn)))
  (trans (sym (ℕP.+-identityʳ (q ℕ.* W n k)))
         (cong (q ℕ.* W n k ℕ.+_) (sym δ0)))))

W-step-eq : ∀ n k → k ≡ suc n → W (suc n) k ≡ q ℕ.* W n k ℕ.+ ind (ℕP._≟_ k (suc n))
W-step-eq n .(suc n) refl = trans (W-yes (suc n) (suc n) ℕP.≤-refl)
  (trans (cong (q ^_) (ℕP.n∸n≡0 (suc n)))
  (sym (cong₂ ℕ._+_ (trans (cong (q ℕ.*_) (W-zero n (suc n) (ℕP.1+n≰n))) (ℕP.*-zeroʳ q))
                    (ind-true (ℕP._≟_ (suc n) (suc n)) refl))))

W-step-gt : ∀ n k → suc n ℕ.< k → ind (ℕP._≟_ k (suc n)) ≡ 0 →
  W (suc n) k ≡ q ℕ.* W n k ℕ.+ ind (ℕP._≟_ k (suc n))
W-step-gt n k gt δ0 = trans (W-zero (suc n) k (ℕP.<⇒≱ gt))
  (sym (cong₂ ℕ._+_ (trans (cong (q ℕ.*_) (W-zero n k (ℕP.<⇒≱ (ℕP.<-trans (ℕP.n<1+n n) gt)))) (ℕP.*-zeroʳ q))
                    δ0))

-- Recursion for W: W (suc n) k = q·W n k + [k = suc n].
W-step : ∀ n k → W (suc n) k ≡ q ℕ.* W n k ℕ.+ ind (ℕP._≟_ k (suc n))
W-step n k with ℕP.<-cmp k (suc n)
... | tri< lt ¬eq ¬gt = W-step-lt n k (≤-of-< lt) (ind-zero (ℕP._≟_ k (suc n)) ¬eq)
... | tri≈ ¬lt eq ¬gt = W-step-eq n k eq
... | tri> ¬lt ¬eq gt = W-step-gt n k gt (ind-zero (ℕP._≟_ k (suc n)) (λ eq → ℕP.<⇒≢ gt (sym eq)))

-- Commuting three factors: a·(b·c) = b·(a·c).
swap3 : ∀ a b c → a ℕ.* (b ℕ.* c) ≡ b ℕ.* (a ℕ.* c)
swap3 a b c = trans (sym (ℕP.*-assoc a b c)) (trans (cong (ℕ._* c) (ℕP.*-comm a b)) (ℕP.*-assoc b a c))

-- One cell: a·(s·(q·w + d)) = q·(a·(s·w)) + a·(s·d).
mul-step : ∀ a s w d → a ℕ.* (s ℕ.* (q ℕ.* w ℕ.+ d)) ≡ q ℕ.* (a ℕ.* (s ℕ.* w)) ℕ.+ a ℕ.* (s ℕ.* d)
mul-step a s w d = trans (cong (a ℕ.*_) (ℕP.*-distribˡ-+ s (q ℕ.* w) d))
  (trans (ℕP.*-distribˡ-+ a (s ℕ.* (q ℕ.* w)) (s ℕ.* d))
    (cong (ℕ._+ a ℕ.* (s ℕ.* d)) (trans (cong (a ℕ.*_) (swap3 s q w)) (swap3 a q (s ℕ.* w)))))

-- Linearity of a finite sum in ℕ.
sum-lin : ∀ {m} (c : ℕ) (f g : Fin m → ℕ) → sum (λ x → c ℕ.* f x ℕ.+ g x) ≡ c ℕ.* sum f ℕ.+ sum g
sum-lin c f g = trans (∑-distrib-+ (λ x → c ℕ.* f x) g) (cong (ℕ._+ sum g) (sum-mul c f))

-- The summand of FN at (e, i, j), and the summand of G at (e, i, j).
cell : (e : ℕ) → Fin (q ^ suc e) → ℕ → ℕ → ℕ
cell e i j m = irrI e i ℕ.* (suc e ℕ.* W m ((suc j) ℕ.* (suc e)))

cellδ : (e : ℕ) → Fin (q ^ suc e) → ℕ → ℕ → ℕ
cellδ e i j m = irrI e i ℕ.* (suc e ℕ.* ind (ℕP._≟_ ((suc j) ℕ.* (suc e)) m))

cell-step : ∀ e i j n → cell e i j (suc n) ≡ q ℕ.* cell e i j n ℕ.+ cellδ e i j (suc n)
cell-step e i j n = trans (cong (irrI e i ℕ.*_) (cong (suc e ℕ.*_) (W-step n ((suc j) ℕ.* (suc e)))))
  (mul-step (irrI e i) (suc e) (W n ((suc j) ℕ.* (suc e))) (ind (ℕP._≟_ ((suc j) ℕ.* (suc e)) (suc n))))

-- G N m: the sum of the δ-parts; FN N m: the full double count.
G : ℕ → ℕ → ℕ
G N m = sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
          cellδ (toℕ e) i (toℕ j) m)))

FN-step : ∀ N n → FN N (suc n) ≡ q ℕ.* FN N n ℕ.+ G N (suc n)
FN-step N n = trans FN-unfold-step (trans s1 (trans s2 (trans s3 s4)))
  where
  s1 : sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) (suc n))))
       ≡ sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
          q ℕ.* cell (toℕ e) i (toℕ j) n ℕ.+ cellδ (toℕ e) i (toℕ j) (suc n))))
  s1 = sum-cong (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) (suc n))))
         (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
          q ℕ.* cell (toℕ e) i (toℕ j) n ℕ.+ cellδ (toℕ e) i (toℕ j) (suc n))))
         (λ e → sum-cong (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) (suc n)))
           (λ i → sum (λ (j : Fin N) → q ℕ.* cell (toℕ e) i (toℕ j) n ℕ.+ cellδ (toℕ e) i (toℕ j) (suc n)))
           (λ i → sum-cong (λ (j : Fin N) → cell (toℕ e) i (toℕ j) (suc n))
             (λ (j : Fin N) → q ℕ.* cell (toℕ e) i (toℕ j) n ℕ.+ cellδ (toℕ e) i (toℕ j) (suc n))
             (λ j → cell-step (toℕ e) i (toℕ j) n)))
  FN-unfold-step : FN N (suc n) ≡ sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) (suc n))))
  FN-unfold-step = refl
  s2 : sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
          q ℕ.* cell (toℕ e) i (toℕ j) n ℕ.+ cellδ (toℕ e) i (toℕ j) (suc n))))
       ≡ sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
          q ℕ.* sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n) ℕ.+ sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))
  s2 = sum-cong (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
          q ℕ.* cell (toℕ e) i (toℕ j) n ℕ.+ cellδ (toℕ e) i (toℕ j) (suc n))))
         (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
          q ℕ.* sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n) ℕ.+ sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))
         (λ e → sum-cong (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) →
          q ℕ.* cell (toℕ e) i (toℕ j) n ℕ.+ cellδ (toℕ e) i (toℕ j) (suc n)))
         (λ (i : Fin (q ^ suc (toℕ e))) → q ℕ.* sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n) ℕ.+ sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n)))
         (λ i → sum-lin q (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n) (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))
  s3 : sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
          q ℕ.* sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n) ℕ.+ sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))
       ≡ sum (λ (e : Fin N) → q ℕ.* sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n))
          ℕ.+ sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))
  s3 = sum-cong (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
          q ℕ.* sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n) ℕ.+ sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))
         (λ (e : Fin N) → q ℕ.* sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n))
          ℕ.+ sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))
         (λ e → sum-lin q (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n))
          (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))
  s4 : sum (λ (e : Fin N) → q ℕ.* sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n))
          ℕ.+ sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))
       ≡ q ℕ.* FN N n ℕ.+ G N (suc n)
  s4 = sum-lin q (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cell (toℕ e) i (toℕ j) n)))
          (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) (suc n))))

-- Consequence of FN-eq at n and suc n: the δ-part equals q^(suc n).
G-eq : ∀ N n → suc n ℕ.≤ N → G N (suc n) ≡ q ^ suc n
G-eq N n le = ℕP.+-cancelˡ-≡ (q ℕ.* (n ℕ.* q ^ n)) _ _ pC
  where
  e0 : FN N n ≡ n ℕ.* q ^ n
  e0 = FN-eq N n (ℕP.≤-trans (ℕP.n≤1+n n) le)
  pA1 : q ℕ.* FN N n ℕ.+ G N (suc n) ≡ q ℕ.* (n ℕ.* q ^ n) ℕ.+ G N (suc n)
  pA1 = cong (λ t → q ℕ.* t ℕ.+ G N (suc n)) e0
  pA2 : FN N (suc n) ≡ q ℕ.* FN N n ℕ.+ G N (suc n)
  pA2 = FN-step N n
  pA3 : FN N (suc n) ≡ (suc n) ℕ.* q ^ suc n
  pA3 = FN-eq N (suc n) le
  pA : q ℕ.* (n ℕ.* q ^ n) ℕ.+ G N (suc n) ≡ (suc n) ℕ.* q ^ suc n
  pA = trans (sym pA1) (trans (sym pA2) pA3)
  pB : (suc n) ℕ.* q ^ suc n ≡ q ^ suc n ℕ.+ q ℕ.* (n ℕ.* q ^ n)
  pB = cong (q ^ suc n ℕ.+_) (sym (swap3 q n (q ^ n)))
  pC : q ℕ.* (n ℕ.* q ^ n) ℕ.+ G N (suc n) ≡ q ℕ.* (n ℕ.* q ^ n) ℕ.+ q ^ suc n
  pC = trans pA (trans pB (ℕP.+-comm (q ^ suc n) (q ℕ.* (n ℕ.* q ^ n))))

------------------------------------------------------------------------
-- Reduction to divisors: for 1 ≤ m ≤ N, #{j < N : (j+1)(e+1) = m} = [e+1 divides m].

zero-impossible : 1 ℕ.≤ 0 → ⊥
zero-impossible ()

cdiv-suc : ∀ N e m → m ℕ.≤ N → ∀ j0 → m ≡ suc j0 ℕ.* suc e →
  sum (λ (j : Fin N) → ind (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc e)) m)) ≡ 1
cdiv-suc N e m le j0 eq = trans (sum-single (λ (j : Fin N) → ind (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc e)) m)) i0 off) fi0
  where
  kle : suc j0 ℕ.≤ m
  kle = subst (λ x → suc j0 ℕ.≤ x) (sym eq) (≤-mul-suc (suc j0) e)
  lt : j0 ℕ.< N
  lt = ℕP.≤-trans (ℕP.n<1+n j0) (ℕP.≤-trans kle le)
  i0 : Fin N
  i0 = Fin.fromℕ< lt
  fi0 : ind (ℕP._≟_ ((suc (toℕ i0)) ℕ.* (suc e)) m) ≡ 1
  fi0 = ind-true (ℕP._≟_ ((suc (toℕ i0)) ℕ.* (suc e)) m)
          (trans (cong (λ t → suc t ℕ.* suc e) (FinP.toℕ-fromℕ< lt)) (sym eq))
  off : ∀ j → j ≢ i0 → ind (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc e)) m) ≡ 0
  off j ne = ind-zero (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc e)) m) (λ p → ne (FinP.toℕ-injective (
      trans (ℕP.suc-injective (ℕP.*-cancelʳ-≡ (suc (toℕ j)) (suc j0) (suc e) (trans p eq)))
            (sym (FinP.toℕ-fromℕ< lt)))))

cdiv-by : ∀ N e m → 1 ℕ.≤ m → m ℕ.≤ N → (d : Dec (suc e DivN.∣ m)) →
  sum (λ (j : Fin N) → ind (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc e)) m)) ≡ ind d
cdiv-by N e m pos le (yes (DivN.divides zero eq)) = ⊥-elim (zero-impossible (subst (λ x → 1 ℕ.≤ x) eq pos))
cdiv-by N e m pos le (yes (DivN.divides (suc k) eq)) = cdiv-suc N e m le k eq
cdiv-by N e m pos le (no ¬d) = sum-zero-ℕ (λ (j : Fin N) → ind (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc e)) m))
  (λ (j : Fin N) → ind-zero (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc e)) m) (λ p → ¬d (DivN.divides (suc (toℕ j)) (sym p))))

-- Summing over j gives the divisibility indicator.
cdiv-eq : ∀ N e m → 1 ℕ.≤ m → m ℕ.≤ N →
  sum (λ (j : Fin N) → ind (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc e)) m)) ≡ ind (DivN._∣?_ (suc e) m)
cdiv-eq N e m pos le = cdiv-by N e m pos le (DivN._∣?_ (suc e) m)

-- G N m is the weighted count of irreducibles whose degree divides m.
G-div : ∀ N m → 1 ℕ.≤ m → m ℕ.≤ N →
  G N m ≡ sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
            irrI (toℕ e) i ℕ.* (suc (toℕ e) ℕ.* ind (DivN._∣?_ (suc (toℕ e)) m))))
G-div N m pos le = sum-cong _ _ (λ e → sum-cong _ _ (λ i → inner-i e i))
  where
  inner-i : ∀ (e : Fin N) (i : Fin (q ^ suc (toℕ e))) →
    sum (λ (j : Fin N) → cellδ (toℕ e) i (toℕ j) m)
    ≡ irrI (toℕ e) i ℕ.* (suc (toℕ e) ℕ.* ind (DivN._∣?_ (suc (toℕ e)) m))
  inner-i e i = trans (sum-mul (irrI (toℕ e) i) (λ (j : Fin N) → suc (toℕ e) ℕ.* ind (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc (toℕ e))) m)))
    (cong (irrI (toℕ e) i ℕ.*_) (trans (sum-mul (suc (toℕ e)) (λ (j : Fin N) → ind (ℕP._≟_ ((suc (toℕ j)) ℕ.* (suc (toℕ e))) m)))
      (cong (suc (toℕ e) ℕ.*_) (cdiv-eq N (toℕ e) m pos le))))

-- Gauss's identity: Σ_{d | m} d·I_d = q^m for m ≥ 1, where I_d = Σ_{i < q^d} [monicAt d i is irreducible].
gauss-identity : ∀ n → sum (λ (e : Fin (suc n)) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
    irrI (toℕ e) i ℕ.* (suc (toℕ e) ℕ.* ind (DivN._∣?_ (suc (toℕ e)) (suc n)))))
  ≡ q ^ suc n
gauss-identity n = trans (sym (G-div (suc n) (suc n) (s≤s z≤n) ℕP.≤-refl)) (G-eq (suc n) n ℕP.≤-refl)

------------------------------------------------------------------------
-- Existence: for every k there is a monic irreducible polynomial of degree suc k.

-- The contribution of the class of degree suc e to the identity at degree m.
Tsum : ℕ → ℕ → ℕ
Tsum e m = sum (λ (i : Fin (q ^ suc e)) → irrI e i ℕ.* (suc e ℕ.* ind (DivN._∣?_ (suc e) m)))

Tsum-zero : ∀ n → sum (λ (e : Fin (suc n)) → Tsum (toℕ e) (suc n)) ≡ q ^ suc n
Tsum-zero n = gauss-identity n

ind-le1 : ∀ {Q : Set} (d : Dec Q) → ind d ℕ.≤ 1
ind-le1 (yes _) = ℕP.≤-refl
ind-le1 (no _) = z≤n

ind-self : ∀ e → ind (DivN._∣?_ (suc e) (suc e)) ≡ 1
ind-self e = ind-true (DivN._∣?_ (suc e) (suc e)) (DivN.divides 1 (sym (ℕP.*-identityˡ (suc e))))

sum-mono : ∀ {n} (f g : Fin n → ℕ) → (∀ i → f i ℕ.≤ g i) → sum f ℕ.≤ sum g
sum-mono {zero} f g h = ℕP.≤-refl
sum-mono {suc n} f g h = ℕP.+-mono-≤ (h Fin.zero) (sum-mono (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i)))

elem≤sum : ∀ {n} (f : Fin n → ℕ) (x : Fin n) → f x ℕ.≤ sum f
elem≤sum {suc n} f Fin.zero = ℕP.m≤m+n (f Fin.zero) (sum (λ i → f (Fin.suc i)))
elem≤sum {suc n} f (Fin.suc x) = ℕP.≤-trans (elem≤sum (λ i → f (Fin.suc i)) x)
  (ℕP.m≤n+m (sum (λ i → f (Fin.suc i))) (f Fin.zero))

-- Monotonicity in the divisibility indicator: Tsum e m ≤ Tsum e (suc e).
ind-bound : ∀ e m → ind (DivN._∣?_ (suc e) m) ℕ.≤ ind (DivN._∣?_ (suc e) (suc e))
ind-bound e m = ℕP.≤-trans (ind-le1 (DivN._∣?_ (suc e) m)) (ℕP.≤-reflexive (sym (ind-self e)))

Tsum-le : ∀ e m → Tsum e m ℕ.≤ Tsum e (suc e)
Tsum-le e m = sum-mono (λ (i : Fin (q ^ suc e)) → irrI e i ℕ.* (suc e ℕ.* ind (DivN._∣?_ (suc e) m)))
  (λ (i : Fin (q ^ suc e)) → irrI e i ℕ.* (suc e ℕ.* ind (DivN._∣?_ (suc e) (suc e))))
  (λ (i : Fin (q ^ suc e)) → ℕP.*-mono-≤ (ℕP.≤-refl {irrI e i}) (ℕP.*-mono-≤ (ℕP.≤-refl {suc e}) (ind-bound e m)))

-- Tsum e (suc e) ≤ q^(suc e), from the identity at suc e.
Tsum-elem : ∀ e → Tsum e (suc e) ℕ.≤ q ^ suc e
Tsum-elem e = subst (λ x → Tsum x (suc e) ℕ.≤ q ^ suc e) (FinP.toℕ-fromℕ e)
  (ℕP.≤-trans (elem≤sum (λ x → Tsum (toℕ x) (suc e)) (Fin.fromℕ e)) (ℕP.≤-reflexive (Tsum-zero e)))

Tsum-bound : ∀ x e m → x ≡ e → Tsum x m ℕ.≤ q ^ suc e
Tsum-bound x e m refl = ℕP.≤-trans (Tsum-le x m) (Tsum-elem x)

toℕ-inject₁ : ∀ {n} (e : Fin n) → toℕ (inject₁ e) ≡ toℕ e
toℕ-inject₁ Fin.zero = refl
toℕ-inject₁ (Fin.suc e) = cong suc (toℕ-inject₁ e)

-- Splitting off the last element of a sum over Fin (suc k).
sumlast : ∀ {k} (f : Fin (suc k) → ℕ) → sum f ≡ sum (λ e → f (inject₁ e)) ℕ.+ f (Fin.fromℕ k)
sumlast {zero} f = ℕP.+-comm (f Fin.zero) 0
sumlast {suc k} f = trans (cong (f Fin.zero ℕ.+_) (sumlast (λ i → f (Fin.suc i))))
  (sym (ℕP.+-assoc (f Fin.zero) (sum (λ e → f (Fin.suc (inject₁ e)))) (f (Fin.suc (Fin.fromℕ k)))))

-- x + x ≤ q·x for q ≥ 2.
dbl≤ : ∀ x → 2 ℕ.≤ q → x ℕ.+ x ℕ.≤ q ℕ.* x
dbl-eq : ∀ x → x ℕ.+ x ≡ 2 ℕ.* x
dbl-eq x = cong (x ℕ.+_) (sym (ℕP.*-identityˡ x))
dbl≤ x q2 = ℕP.≤-trans (ℕP.≤-reflexive (dbl-eq x)) (ℕP.*-mono-≤ q2 (ℕP.≤-refl {x}))

-- Geometric bound: Σ_{e<k} q^(e+1) < q^(k+1) when q ≥ 2.
geo : 2 ℕ.≤ q → ∀ k → sum (λ (e : Fin k) → q ^ suc (toℕ e)) ℕ.< q ^ suc k
geo q2 zero = subst (λ x → 0 ℕ.< x) (sym (ℕP.*-identityʳ q)) (ℕP.≤-trans (s≤s z≤n) q2)
geo q2 (suc k) = subst (λ x → x ℕ.< q ^ suc (suc k)) (sym eq1) (ℕP.≤-trans lt1 lt2)
  where
  eq1 : sum (λ (e : Fin (suc k)) → q ^ suc (toℕ e)) ≡ sum (λ (e : Fin k) → q ^ suc (toℕ e)) ℕ.+ q ^ suc k
  eq1 = trans (sumlast (λ (e : Fin (suc k)) → q ^ suc (toℕ e)))
    (cong₂ ℕ._+_ (sum-cong (λ (e : Fin k) → q ^ suc (toℕ (inject₁ e))) (λ e → q ^ suc (toℕ e))
                    (λ e → cong (λ t → q ^ suc t) (toℕ-inject₁ e)))
                 (cong (λ t → q ^ suc t) (FinP.toℕ-fromℕ k)))
  lt1 : sum (λ (e : Fin k) → q ^ suc (toℕ e)) ℕ.+ q ^ suc k ℕ.< q ^ suc k ℕ.+ q ^ suc k
  lt1 = ℕP.+-monoˡ-< (q ^ suc k) (geo q2 k)
  lt2 : q ^ suc k ℕ.+ q ^ suc k ℕ.≤ q ^ suc (suc k)
  lt2 = dbl≤ (q ^ suc k) q2


-- A nonzero sum has a nonzero summand.
exists-nonzero : ∀ {n} (f : Fin n → ℕ) → sum f ≢ 0 → Σ (Fin n) (λ i → f i ≢ 0)
exists-nonzero {zero} f h = ⊥-elim (h refl)
exists-nonzero {suc n} f h = exists-by f h (f Fin.zero ℕP.≟ 0)
  where
  exists-by : ∀ {n} (f : Fin (suc n) → ℕ) → sum f ≢ 0 → Dec (f Fin.zero ≡ 0) → Σ (Fin (suc n)) (λ i → f i ≢ 0)
  exists-by f h (no nz) = Fin.zero , nz
  exists-by f h (yes z) with exists-nonzero (λ j → f (Fin.suc j))
    (λ eq → h (trans (cong (ℕ._+ sum (λ j → f (Fin.suc j))) z) (cong (0 ℕ.+_) eq)))
  ... | i , p = Fin.suc i , p

-- Existence of a monic irreducible polynomial of every degree suc k (q ≥ 2).
irr-exists : 2 ℕ.≤ q → ∀ k → Σ (Fin (q ^ suc k)) (λ i → MF.Irreducible (monicAt (suc k) i) k)
irr-exists q2 k = irr-of-nonzero (exists-nonzero f hT)
  where
  f : Fin (q ^ suc k) → ℕ
  f i = irrI k i ℕ.* (suc k ℕ.* ind (DivN._∣?_ (suc k) (suc k)))
  Asum : ℕ
  Asum = sum (λ (e : Fin k) → Tsum (toℕ (inject₁ e)) (suc k))
  Asum< : Asum ℕ.< q ^ suc k
  Asum≤ : Asum ℕ.≤ sum (λ (e : Fin k) → q ^ suc (toℕ e))
  Asum≤ = sum-mono (λ (e : Fin k) → Tsum (toℕ (inject₁ e)) (suc k)) (λ (e : Fin k) → q ^ suc (toℕ e))
    (λ (e : Fin k) → Tsum-bound (toℕ (inject₁ e)) (toℕ e) (suc k) (toℕ-inject₁ e))
  Asum< = ℕP.≤-<-trans Asum≤ (geo q2 k)
  Sfull : Asum ℕ.+ Tsum (toℕ (Fin.fromℕ k)) (suc k) ≡ q ^ suc k
  Sfull = trans (sym (sumlast (λ (e : Fin (suc k)) → Tsum (toℕ e) (suc k)))) (Tsum-zero k)
  hT : sum f ≢ 0
  hT z = ℕP.<⇒≢ Asum< eqA
    where
    Tk0 : Tsum (toℕ (Fin.fromℕ k)) (suc k) ≡ 0
    Tk0 = trans (cong (λ x → Tsum x (suc k)) (FinP.toℕ-fromℕ k)) z
    eqA : Asum ≡ q ^ suc k
    eqA = trans (sym (ℕP.+-identityʳ Asum)) (trans (cong (Asum ℕ.+_) (sym Tk0)) Sfull)
  irr-of-nonzero : Σ (Fin (q ^ suc k)) (λ i → f i ≢ 0) → Σ (Fin (q ^ suc k)) (λ i → MF.Irreducible (monicAt (suc k) i) k)
  irr-of-nonzero (i , nz) = i , irrInd-irr k i (irr-val (irrI-01 k i))
    where
    irr-val : irrI k i ≡ 0 ⊎ irrI k i ≡ 1 → irrI k i ≡ 1
    irr-val (inj₂ o) = o
    irr-val (inj₁ z) = ⊥-elim (nz (cong (λ t → t ℕ.* (suc k ℕ.* ind (DivN._∣?_ (suc k) (suc k)))) z))

-- Two distinct elements of Fin q force q ≥ 2.
fin2 : ∀ {r} (a b : Fin r) → toℕ a ≢ toℕ b → 2 ℕ.≤ r
fin2 {zero} a _ _ = ⊥-elim (ℕP.n≮0 (FinP.toℕ<n a))
fin2 {suc zero} a b ne = ⊥-elim (ne (trans (lt1⇒0 (toℕ a) (FinP.toℕ<n a)) (sym (lt1⇒0 (toℕ b) (FinP.toℕ<n b)))))
  where
  lt1⇒0 : ∀ x → x ℕ.< 1 → x ≡ 0
  lt1⇒0 zero _ = refl
  lt1⇒0 (suc x) (s≤s ())
fin2 {suc (suc r)} _ _ _ = s≤s (s≤s z≤n)

q2 : 2 ℕ.≤ q
q2 = fin2 (to 𝟘) (to 𝟙) (λ eq → nontrivial (sym (trans (sym (from-to 𝟘)) (trans (cong from (FinP.toℕ-injective eq)) (from-to 𝟙)))))

-- Every degree suc k has a monic irreducible polynomial over F_q.
monic-irreducible-exists : ∀ k → Σ (Fin (q ^ suc k)) (λ i → MF.Irreducible (monicAt (suc k) i) k)
monic-irreducible-exists k = irr-exists q2 k
