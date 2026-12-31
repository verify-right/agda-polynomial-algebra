{-# OPTIONS --safe --without-K #-}
-- The factorisation identity for monic polynomials, in the form used by the Gauss identity.
--
-- For a monic irreducible P of degree suc e and a monic f, let cnt_P(f) be the number of
-- irreducible factors of f associated to P. Summed over all irreducible P of degree at most n,
-- weighted by their degree, the counts add up to deg f (`factor-sum`).

open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (¬_)

module Algebra.Polynomial.MonicDivisorSum {A : Set}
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
open import Data.Product.Base using (∃; Σ; _×_; _,_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _≤_; z≤n; s≤s)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Base as Fin
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Function.Base using (_∘_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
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

------------------------------------------------------------------------
-- Generic facts about indicators and finite sums.

ind-true : ∀ {Q : Set} (d : Dec Q) → Q → ind d ≡ 1
ind-true (yes _) _ = refl
ind-true (no ¬q) q = ⊥-elim (¬q q)

ind-false : ∀ {Q : Set} (d : Dec Q) → ¬ Q → ind d ≡ 0
ind-false (yes p) ¬q = ⊥-elim (¬q p)
ind-false (no _) _ = refl

ind-cong : ∀ {Q R : Set} (dQ : Dec Q) (dR : Dec R) → (Q → R) → (R → Q) → ind dQ ≡ ind dR
ind-cong (yes _) (yes _) _ _ = refl
ind-cong (yes p) (no ¬r) f _ = ⊥-elim (¬r (f p))
ind-cong (no ¬q) (yes r) _ g = ⊥-elim (¬q (g r))
ind-cong (no _) (no _) _ _ = refl

-- Summing a constant multiple.
sum-scale : ∀ {n} (f : Fin n → ℕ) (c : ℕ) → sum (λ i → f i ℕ.* c) ≡ sum f ℕ.* c
sum-scale {zero} f c = refl
sum-scale {suc n} f c = trans (cong (f Fin.zero ℕ.* c ℕ.+_) (sum-scale (f ∘ Fin.suc) c))
  (sym (ℕP.*-distribʳ-+ c (f Fin.zero) (sum (f ∘ Fin.suc))))

sum-zero-ℕ : ∀ {n} (f : Fin n → ℕ) → (∀ i → f i ≡ 0) → sum f ≡ 0
sum-zero-ℕ f z = sum-zeros f z

sum-cong : ∀ {n} (f g : Fin n → ℕ) → (∀ i → f i ≡ g i) → sum f ≡ sum g
sum-cong f g h = sum-cong-≗ {x = f} {y = g} h

-- The number of j < n with j + 1 ≤ c is c, when c ≤ n.
count-le : ∀ n c → c ≤ n → sum (λ (j : Fin n) → ind (ℕP._≤?_ (suc (toℕ j)) c)) ≡ c
count-le zero zero _ = refl
count-le (suc n) zero _ = sum-zero-ℕ (λ (j : Fin (suc n)) → ind (ℕP._≤?_ (suc (toℕ j)) zero)) (λ j → ind-false (ℕP._≤?_ (suc (toℕ j)) zero) (λ ()))
count-le (suc n) (suc c) (s≤s le) = trans (cong₂ ℕ._+_ (ind-true (ℕP._≤?_ (suc zero) (suc c)) (s≤s z≤n))
    (count-le-shift n c le)) refl
  where
  count-le-shift : ∀ n c → c ≤ n → sum (λ (j : Fin n) → ind (ℕP._≤?_ (suc (suc (toℕ j))) (suc c))) ≡ c
  count-le-shift n c le = trans (sum-cong-≗ (λ (j : Fin n) → ind-cong (ℕP._≤?_ (suc (suc (toℕ j))) (suc c))
    (ℕP._≤?_ (suc (toℕ j)) c) (λ { (s≤s p) → p }) (λ p → s≤s p))) (count-le n c le)

------------------------------------------------------------------------
-- Degrees of factor lists.

listDeg : List MonicIrr → ℕ
listDeg [] = zero
listDeg (x ∷ L) = suc (deg-of x) ℕ.+ listDeg L

prodL-deg : ∀ L → Degree (prodL L) (listDeg L)
prodL-deg [] = const1-degree
prodL-deg (factor-of {P} {k} I M ∷ L) = Deg.Domain.degree-* MF.integral (MF.Irreducible.f-degree I) (prodL-deg L)

------------------------------------------------------------------------
-- Divisibility by an irreducible of degree suc e, and the list counts.

-- The decision "monicAt (suc e) i divides x".
decE : ∀ e i → (x : MonicIrr) → Dec (monicAt (suc e) i ∣ poly-of x)
decE e i x = MF.divides? (monicAt (suc e) i) (poly-of x) (monic-degree (monicAt-of (suc e) i))

-- The number of entries of L associated to monicAt (suc e) i.
cntE : ∀ e i → List MonicIrr → ℕ
cntE e i L = cnt (decE e i) L

-- The 0/1 indicator of irreducibility of monicAt (suc e) i.
irrI : ∀ e i → ℕ
irrI e i = not-ind (search (monicAt (suc e) i) e)

step-ind : ∀ {Q : Set} (d : Dec Q) (n : ℕ) → step (decBool d) n ≡ ind d ℕ.+ n
step-ind (yes _) n = refl
step-ind (no _) n = refl

-- Adding an entry adds its indicator.
cntE-cons : ∀ e i x L → cntE e i (x ∷ L) ≡ ind (decE e i x) ℕ.+ cntE e i L
cntE-cons e i x L = step-ind (decE e i x) (cnt (decE e i) L)

-- If monicAt (suc e) i is irreducible, its multiplicity in a factor list L is at most listDeg L / suc e.
cntE-bound : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → ∀ L → cntE e i L ℕ.* suc e ℕ.≤ listDeg L
cntE-bound e i I [] = z≤n
cntE-bound e i I (x ∷ L) = aux (decBool (decE e i x)) refl
  where
  IH : cntE e i L ℕ.* suc e ℕ.≤ listDeg L
  IH = cntE-bound e i I L
  aux : (b : Bool) → decBool (decE e i x) ≡ b → cntE e i (x ∷ L) ℕ.* suc e ℕ.≤ listDeg (x ∷ L)
  aux true eq = subst (λ m → m ℕ.* suc e ℕ.≤ listDeg (x ∷ L))
    (cnt-true {dec = decE e i} {x = x} {L = L} eq)
    (ℕP.+-mono-≤ (ℕP.≤-reflexive (cong suc (assoc-deg I (monicAt-of (suc e) i) x (decBool-true (decE e i x) eq)))) IH)
  aux false eq = subst (λ m → m ℕ.* suc e ℕ.≤ listDeg (x ∷ L))
    (sym (cnt-false {dec = decE e i} {x = x} {L = L} eq))
    (ℕP.≤-trans IH (ℕP.m≤n+m (listDeg L) (suc (deg-of x))))

------------------------------------------------------------------------
-- The weighted count over the universe of degree suc e, for one factor x and for a list L.

term : (e : ℕ) → MonicIrr → Fin (q ^ suc e) → ℕ
term e x i = irrI e i ℕ.* (suc e ℕ.* ind (decE e i x))

UX : ℕ → MonicIrr → ℕ
UX e x = sum (λ (i : Fin (q ^ suc e)) → term e x i)

UL : ℕ → List MonicIrr → ℕ
UL e L = sum (λ (i : Fin (q ^ suc e)) → irrI e i ℕ.* (suc e ℕ.* cntE e i L))

-- Terms vanish unless monicAt (suc e) i is an irreducible associated to x.
term-zero : ∀ e i (x : MonicIrr) →
  (MF.Irreducible (monicAt (suc e) i) e → monicAt (suc e) i ∣ poly-of x → ⊥) →
  not-ind (search (monicAt (suc e) i) e) ℕ.* (suc e ℕ.* ind (decE e i x)) ≡ 0
term-zero e i x H with search (monicAt (suc e) i) e
... | yes _ = refl
... | no ¬w with decE e i x
...   | yes p = ⊥-elim (H (irreducible-of (monicAt-of (suc e) i) ¬w) p)
...   | no ¬p = trans (cong (not-ind (no ¬w) ℕ.*_) (ℕP.*-zeroʳ (suc e))) (ℕP.*-zeroʳ (not-ind (no ¬w)))

-- Summing the weighted count for a factor of another degree gives zero.
UX-zero : ∀ e (x : MonicIrr) → deg-of x ≢ e → UX e x ≡ 0
UX-zero e x ne = sum-zero-ℕ _ (λ i → term-zero e i x (λ I p → ne (sym (assoc-deg I (monicAt-of (suc e) i) x p))))

-- For a factor x of degree suc e0, the weighted count over the universe of degree suc e0 is suc e0.
UX-point : ∀ (P : Poly) (e0 : ℕ) (J : MF.Irreducible P e0) (MX : MonicOf P (suc e0)) →
  UX e0 (factor-of J MX) ≡ suc e0
UX-point P e0 J MX = trans (sum-single (λ i → term e0 (factor-of J MX) i) i0 off)
    (trans (cong₂ ℕ._*_ irrI-val (cong (suc e0 ℕ.*_) ind-val))
      (trans (ℕP.*-identityˡ (suc e0 ℕ.* 1)) (ℕP.*-identityʳ (suc e0))))
  where
  i0 : Fin (q ^ suc e0)
  i0 = index to from from-to to-from MX
  e′ : monicAt (suc e0) i0 ≈ₚ P
  e′ = monicAt-index (suc e0) MX
  off : ∀ i → i ≢ i0 → term e0 (factor-of J MX) i ≡ 0
  off i ne = term-zero e0 i (factor-of J MX) (λ I p → ne (trans (sym (index-monicAt (suc e0) i))
    (index-respects to from from-to to-from (monicAt-of (suc e0) i) MX
      (≈-sym (assoc-MI I (monicAt-of (suc e0) i) (factor-of J MX) p)))))
  irrI-val : not-ind (search (monicAt (suc e0) i0) e0) ≡ 1
  irrI-val = irrInd-true e0 i0 (irr-cong J (≈-sym e′))
  ind-val : ind (decE e0 i0 (factor-of J MX)) ≡ 1
  ind-val = ind-true (decE e0 i0 (factor-of J MX))
    (divides (const 1#) (≈-trans (≈-sym e′) (≈-sym (*-identityˡ (monicAt (suc e0) i0)))))

-- The single-factor identity, summed over all degrees below N.
UX-single : ∀ N (x : MonicIrr) → suc (deg-of x) ≤ N → sum (λ (e : Fin N) → UX (toℕ e) x) ≡ suc (deg-of x)
UX-single N (factor-of {P} {e0} J MX) le = trans (sum-single (λ e → UX (toℕ e) (factor-of J MX)) e0F off)
    (trans (cong (λ a → UX a (factor-of J MX)) (FinP.toℕ-fromℕ< le)) (UX-point P e0 J MX))
  where
  e0F : Fin N
  e0F = fromℕ< le
  off : ∀ e → e ≢ e0F → UX (toℕ e) (factor-of J MX) ≡ 0
  off e ne = UX-zero (toℕ e) (factor-of J MX) (λ eq → ne (FinP.toℕ-injective (trans (sym eq) (sym (FinP.toℕ-fromℕ< le)))))

-- Splitting a factor off a list.
UL-cons : ∀ e x L → UL e (x ∷ L) ≡ UX e x ℕ.+ UL e L
UL-cons e x L = trans (sum-cong (λ (i : Fin (q ^ suc e)) → irrI e i ℕ.* (suc e ℕ.* cntE e i (x ∷ L)))
    (λ i → irrI e i ℕ.* (suc e ℕ.* (ind (decE e i x) ℕ.+ cntE e i L)))
    (λ i → cong (λ t → irrI e i ℕ.* (suc e ℕ.* t)) (cntE-cons e i x L)))
  (trans (sum-cong (λ (i : Fin (q ^ suc e)) → irrI e i ℕ.* (suc e ℕ.* (ind (decE e i x) ℕ.+ cntE e i L)))
    (λ i → (irrI e i ℕ.* (suc e ℕ.* ind (decE e i x))) ℕ.+ (irrI e i ℕ.* (suc e ℕ.* cntE e i L)))
    (λ i → dist (irrI e i) (suc e) (ind (decE e i x)) (cntE e i L)))
    (∑-distrib-+ (λ i → term e x i) (λ i → irrI e i ℕ.* (suc e ℕ.* cntE e i L))))
  where
  dist : ∀ a s u v → a ℕ.* (s ℕ.* (u ℕ.+ v)) ≡ (a ℕ.* (s ℕ.* u)) ℕ.+ (a ℕ.* (s ℕ.* v))
  dist a s u v = trans (cong (a ℕ.*_) (ℕP.*-distribˡ-+ s u v)) (ℕP.*-distribˡ-+ a (s ℕ.* u) (s ℕ.* v))

-- The weighted count of a list whose degrees fit below N.
UL-sum : ∀ (L : List MonicIrr) N → listDeg L ≤ N → sum (λ (e : Fin N) → UL (toℕ e) L) ≡ listDeg L
UL-sum [] N _ = sum-zero-ℕ (λ (e : Fin N) → UL (toℕ e) []) (λ e → UL-nil (toℕ e))
  where
  UL-nil : ∀ e → UL e [] ≡ 0
  UL-nil e = sum-zero-ℕ (λ (i : Fin (q ^ suc e)) → irrI e i ℕ.* (suc e ℕ.* cntE e i []))
    (λ i → trans (cong (irrI e i ℕ.*_) (ℕP.*-zeroʳ (suc e))) (ℕP.*-zeroʳ (irrI e i)))
UL-sum (x ∷ L) N le = trans step1 (trans step2 step3)
  where
  step1 : sum (λ (e : Fin N) → UL (toℕ e) (x ∷ L)) ≡ sum (λ (e : Fin N) → UX (toℕ e) x ℕ.+ UL (toℕ e) L)
  step1 = sum-cong (λ (e : Fin N) → UL (toℕ e) (x ∷ L)) (λ e → UX (toℕ e) x ℕ.+ UL (toℕ e) L) (λ e → UL-cons (toℕ e) x L)
  step2 : sum (λ (e : Fin N) → UX (toℕ e) x ℕ.+ UL (toℕ e) L)
    ≡ sum (λ (e : Fin N) → UX (toℕ e) x) ℕ.+ sum (λ (e : Fin N) → UL (toℕ e) L)
  step2 = ∑-distrib-+ (λ (e : Fin N) → UX (toℕ e) x) (λ (e : Fin N) → UL (toℕ e) L)
  step3 : sum (λ (e : Fin N) → UX (toℕ e) x) ℕ.+ sum (λ (e : Fin N) → UL (toℕ e) L) ≡ listDeg (x ∷ L)
  step3 = cong₂ ℕ._+_ (UX-single N x (ℕP.≤-trans (ℕP.m≤m+n (suc (deg-of x)) (listDeg L)) le))
    (UL-sum L N (ℕP.≤-trans (ℕP.m≤n+m (listDeg L) (suc (deg-of x))) le))
