{-# OPTIONS --safe --without-K #-}
-- Hasse derivatives below q ignore factors X^(l·q), when C(q, i)·1 = 0 for 0 < i < q.
--
-- Let A be a commutative ring and q = m + 1 with C(q, i)·1 = 0 for all
-- 0 < i < q. (In characteristic p this holds for q = p^e; in a finite field
-- with q elements it holds as proved in `Algebra.Polynomial.FiniteFieldBinomial`.)
-- Then, in A[X][T],
--   (X + T)^q = X^q + T^q                       (`BinomialVanishing`),
-- hence (X + T)^(l·q) = (X^q + T^q)^l = X^(l·q) + T^q · r for some r, so the
-- coefficient of T^c vanishes for 0 < c < q:
--   H_c (X^(l·q)) = 0        for 0 < c < q        (`hasse-X-pow-q-zero`),
-- and by the Leibniz rule, for k < q,
--   H_k (g · X^(l·q)) = H_k g · X^(l·q)           (`hasse-mul-X-pow-q`).
-- Also f^q = f(X^q) (`frobenius-poly`) when moreover a^q = a for all a in A.
-- In Stepanov's method this lets the monomials X^(l·q) be treated as
-- constants under the first q - 1 Hasse derivatives.
-- Source: Mathlib/PaperLib `hasseDeriv_mul_X_pow_mul`-type step of Stepanov.lean
-- (google-deepmind/formal-papers, PaperLib/NumberTheory/LegendreSymbol);
-- W. M. Schmidt, Equations over Finite Fields, Chapter I, Lemma 3B.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.HasseFrobenius {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing hiding (_+_; _*_)
open import Algebra.Polynomial.HasseDeriv isRing
open import Algebra.Polynomial.HasseClearing isRing using (pow-+)
import Algebra.BinomialVanishing as BV
open import Polynomial.ListTaylor Ring using (pow)
import Polynomial.ListRing as LR
import Polynomial.ListTaylor as LT
import Polynomial.BoundedSum as BS
import Polynomial.IntegerSolver as IS
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring Ring) using () renaming (_×_ to _×ᴬ_)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring polyRing) using () renaming (_×_ to _×ᴿ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Combinatorics using (_C_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong; subst; _≢_) renaming (trans to ≡-trans)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

private
  module Q = LR polyRing
  module QT = LT polyRing
  module QP = CommutativeRing Q.polyRing
  module QS = IS Q.polyRing

open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Q.polyRing) using () renaming (_^_ to _^ᵠ_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring polyRing) using () renaming (_^_ to _^ᴿ_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using () renaming (_^_ to _^ᴬ_)
import Algebra.Properties.CommutativeSemiring.Exp (CommutativeRing.commutativeSemiring polyRing) as RExp
open import Polynomial.ListTaylor Ring using (compose)
open import Polynomial.ListRing Ring using (cons-decompose)

------------------------------------------------------------------------
-- n · const a = const (n · a), in any polynomial ring.

module ConstMult {c ℓ} (S : CommutativeRing c ℓ) where
  private
    module P = LR S
    module SR = CommutativeRing S
  open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring S) using () renaming (_×_ to _×ˢ_)
  open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring P.polyRing) using () renaming (_×_ to _×ᴾ_)

  const-× : ∀ n a → (n ×ᴾ P.const a) P.≈ₚ P.const (n ×ˢ a)
  const-× zero a = P.coeffs λ { zero → SR.refl ; (suc i) → SR.refl }
  const-× (suc n) a = P.+-cong {P.const a} {P.const a} P.≈-refl (const-× n a)

open ConstMult

------------------------------------------------------------------------
-- Helpers in A[X][T].

private
  ^≈pow : ∀ x n → x ^ᵠ n Q.≈ₚ QT.pow x n
  ^≈pow x zero = Q.≈-refl
  ^≈pow x (suc n) = Q.*-cong {x} {x} Q.≈-refl (^≈pow x n)

  *-nil : ∀ p → p Q.*ₚ [] Q.≈ₚ []
  *-nil p = Q.≈-trans (Q.*-comm p []) (Q.zero-* {[]} p Q.≈-refl)

  const-* : ∀ a b → Q.const a Q.*ₚ Q.const b Q.≈ₚ Q.const (a *ₚ b)
  const-* a b = Q.cons-cong (+-identityʳₚ (a *ₚ b)) Q.≈-refl

  qpow-+ : ∀ x a b → QT.pow x (a + b) Q.≈ₚ QT.pow x a Q.*ₚ QT.pow x b
  qpow-+ x zero b = Q.≈-sym (Q.*-identityˡ (QT.pow x b))
  qpow-+ x (suc a) b = Q.≈-trans (Q.*-cong {x} {x} Q.≈-refl (qpow-+ x a b)) (Q.≈-sym (Q.*-assoc x (QT.pow x a) (QT.pow x b)))

  qpow-cong : ∀ {x y} n → x Q.≈ₚ y → QT.pow x n Q.≈ₚ QT.pow y n
  qpow-cong zero e = Q.≈-refl
  qpow-cong (suc n) e = Q.*-cong e (qpow-cong n e)

  qpow-const : ∀ a n → QT.pow (Q.const a) n Q.≈ₚ Q.const (pow a n)
  qpow-const a zero = Q.≈-refl
  qpow-const a (suc n) = Q.≈-trans (Q.*-cong {Q.const a} {Q.const a} Q.≈-refl (qpow-const a n)) (const-* a (pow a n))

  -- T^n · r has no coefficients below T^n.
  low : ∀ n c r → c < n → Q.coeff (QT.pow Q.X n Q.*ₚ r) c ≈ₚ []
  low zero c r ()
  low (suc n) c r lt = go c lt
    where
    e : (QT.pow Q.X (suc n) Q.*ₚ r) Q.≈ₚ ([] ∷ (QT.pow Q.X n Q.*ₚ r))
    e = Q.≈-trans (Q.*-assoc Q.X (QT.pow Q.X n) r) (Q.X-shift _)
    go : ∀ c → c < suc n → Q.coeff (QT.pow Q.X (suc n) Q.*ₚ r) c ≈ₚ []
    go zero _ = Q.at e zero
    go (suc c) (s≤s lt′) = ≈-trans (Q.at e (suc c)) (low n c r lt′)

  qpow-mul : ∀ q x l → QT.pow x (l * q) Q.≈ₚ QT.pow (QT.pow x q) l
  qpow-mul q x zero = Q.≈-refl
  qpow-mul q x (suc l) = Q.≈-trans (qpow-+ x q (l * q)) (Q.*-cong {QT.pow x q} {QT.pow x q} Q.≈-refl (qpow-mul q x l))

  -- jet of X^n is (X + T)^n.
  embed-X : embed X Q.≈ₚ Q.X
  embed-X = Q.coeffs λ { zero → coeffs λ { zero → refl ; (suc i) → refl } ; (suc zero) → ≈-refl ; (suc (suc k)) → ≈-refl }

  jet-X : jet X Q.≈ₚ QT.plus X
  jet-X = Q.≈-trans (QT.compose-cong (QT.plus X) embed-X) (QT.taylor-X X)

  jet-pow-X : ∀ n → jet (pow X n) Q.≈ₚ QT.pow (QT.plus X) n
  jet-pow-X zero = QT.compose-const (const 1#) (QT.plus X)
  jet-pow-X (suc n) = Q.≈-trans (jet-* X (pow X n)) (Q.*-cong jet-X (jet-pow-X n))

------------------------------------------------------------------------
-- The binomial hypothesis in A[X][T].

module _ {m : ℕ} (van : BV.Vanishing Ring (suc m)) where

  private
    q : ℕ
    q = suc m

    van′ : BV.Vanishing Q.polyRing q
    van′ i 0<i i<q = Q.≈-trans (ConstMult.const-× polyRing (q C i) (CommutativeRing.1# polyRing))
      (Q.≈-trans (Q.cons-cong inner Q.≈-refl) (Q.coeffs λ { zero → ≈-refl ; (suc k) → ≈-refl }))
      where
      inner : ((q C i) ×ᴿ CommutativeRing.1# polyRing) ≈ₚ []
      inner = ≈-trans (ConstMult.const-× Ring (q C i) 1#) (coeffs λ { zero → van i 0<i i<q ; (suc k) → refl })

    aq Yq S : Q.Poly
    aq = Q.const (pow X q)
    Yq = QT.pow Q.X q
    S = aq Q.+ₚ Yq

    plus-split : QT.plus X Q.≈ₚ Q.const X Q.+ₚ Q.X
    plus-split = Q.coeffs λ { zero → ≈-sym (+-identityʳₚ X) ; (suc zero) → ≈-refl ; (suc (suc k)) → ≈-refl }

    -- (X + T)^q = X^q + T^q
    plus-pow : QT.pow (QT.plus X) q Q.≈ₚ S
    plus-pow = Q.≈-trans (qpow-cong q plus-split)
      (Q.≈-trans (Q.≈-sym (^≈pow (Q.const X Q.+ₚ Q.X) q))
        (Q.≈-trans (BV.binomial-vanishing Q.polyRing m van′ (Q.const X) Q.X)
          (Q.+-cong (Q.≈-trans (^≈pow (Q.const X) q) (qpow-const X q)) (^≈pow Q.X q))))

    -- (X^q + T^q)^l = X^(l q) + T^q r
    pow-S : ∀ l → Σ Q.Poly λ r → QT.pow S l Q.≈ₚ Q.const (pow X (l * q)) Q.+ₚ (Yq Q.*ₚ r)
    pow-S zero = [] , Q.≈-sym (Q.≈-trans (Q.+-cong {Q.const (pow X 0)} {Q.const (pow X 0)} Q.≈-refl (*-nil Yq)) (Q.+-identityʳₚ _))
    pow-S (suc l) with pow-S l
    ... | r , e = (aq Q.*ₚ r Q.+ₚ c Q.+ₚ Yq Q.*ₚ r) ,
      Q.≈-trans (Q.*-cong {S} {S} Q.≈-refl e)
      (Q.≈-trans (QS.solve 4 (λ aq Yq c r → (aq QS.:+ Yq) QS.:* (c QS.:+ Yq QS.:* r) QS.:=
                   aq QS.:* c QS.:+ Yq QS.:* ((aq QS.:* r QS.:+ c) QS.:+ Yq QS.:* r)) QP.refl aq Yq c r)
        (Q.+-cong aq-c (Q.≈-refl {Yq Q.*ₚ ((aq Q.*ₚ r Q.+ₚ c) Q.+ₚ Yq Q.*ₚ r)})))
      where
      c : Q.Poly
      c = Q.const (pow X (l * q))
      aq-c : aq Q.*ₚ c Q.≈ₚ Q.const (pow X (suc l * q))
      aq-c = Q.≈-trans (const-* (pow X q) (pow X (l * q))) (Q.cons-cong (≈-sym (pow-+ X q (l * q))) Q.≈-refl)

  -- H_c (X^(l q)) = 0 for 0 < c < q.
  hasse-X-pow-q-zero : ∀ l c → 0 < c → c < suc m → hasse c (pow X (l * suc m)) ≈ₚ []
  hasse-X-pow-q-zero l zero () _
  hasse-X-pow-q-zero l (suc c) _ c<q with pow-S l
  ... | r , e = ≈-trans (Q.at jetE (suc c)) (≈-trans (Q.coeff-+ (Q.const (pow X (l * q))) (Yq Q.*ₚ r) (suc c)) (low q (suc c) r c<q))
    where
    jetE : jet (pow X (l * q)) Q.≈ₚ Q.const (pow X (l * q)) Q.+ₚ (Yq Q.*ₚ r)
    jetE = Q.≈-trans (jet-pow-X (l * q)) (Q.≈-trans (qpow-mul q (QT.plus X) l)
      (Q.≈-trans (qpow-cong l plus-pow) e))

  -- H_k (g X^(l q)) = H_k g · X^(l q) for k < q.
  hasse-mul-X-pow-q : ∀ k g l → k < suc m → hasse k (g *ₚ pow X (l * suc m)) ≈ₚ hasse k g *ₚ pow X (l * suc m)
  hasse-mul-X-pow-q k g l k<q = ≈-trans (leibniz k g h)
    (≈-trans (BS.sumN-single polyRing (suc k) f k (s≤s ℕP.≤-refl) others) last)
    where
    h : Poly
    h = pow X (l * suc m)
    f : ℕ → Poly
    f i = hasse i g *ₚ hasse (k ∸ i) h
    others : ∀ d → d < suc k → d ≢ k → f d ≈ₚ []
    others d d<sk d≢k = ≈-trans (*-cong {hasse d g} {hasse d g} ≈-refl (hasse-X-pow-q-zero l (k ∸ d) 0<c c<q))
      (≈-trans (*-comm (hasse d g) []) (zero-* {[]} (hasse d g) ≈-refl))
      where
      d<k : d < k
      d<k = ℕP.≤∧≢⇒< (ℕP.≤-pred d<sk) d≢k
      0<c : 0 < k ∸ d
      0<c = ℕP.m<n⇒0<n∸m d<k
      c<q : k ∸ d < suc m
      c<q = ℕP.≤-<-trans (ℕP.m∸n≤m k d) k<q
    last : f k ≈ₚ hasse k g *ₚ h
    last = *-cong {hasse k g} {hasse k g} ≈-refl (≈-trans (≈-reflexive′ (cong (λ c → hasse c h) (ℕP.n∸n≡0 k))) (hasse-zero h))
      where
      ≈-reflexive′ : ∀ {p r} → p ≡ r → p ≈ₚ r
      ≈-reflexive′ refl = ≈-refl

------------------------------------------------------------------------
-- f^q = f(X^q) when C(q, i)·1 = 0 for 0 < i < q and a^q = a on A.

module _ {m : ℕ} (van : BV.Vanishing Ring (suc m)) (fix : ∀ a → a ^ᴬ suc m ≡ a) where

  private
    vanR : BV.Vanishing polyRing (suc m)
    vanR i 0<i i<q = ≈-trans (ConstMult.const-× Ring (suc m C i) 1#) (coeffs λ { zero → van i 0<i i<q ; (suc k) → refl })

    ^≈powR′ : ∀ x n → x RExp.^ n ≈ₚ pow x n
    ^≈powR′ x zero = ≈-refl
    ^≈powR′ x (suc n) = *-cong {x} {x} ≈-refl (^≈powR′ x n)

    ^≈powR : ∀ x n → x ^ᴿ n ≈ₚ pow x n
    ^≈powR x zero = ≈-refl
    ^≈powR x (suc n) = *-cong {x} {x} ≈-refl (^≈powR x n)

    -- (const c)^q = const c, using c^q = c
    const-pow : ∀ c n → pow (const c) n ≈ₚ const (c ^ᴬ n)
    const-pow c zero = ≈-refl
    const-pow c (suc n) = ≈-trans (*-cong {const c} {const c} ≈-refl (const-pow c n)) (cons-cong (CommutativeRing.+-identityʳ Ring (c ⊗ (c ^ᴬ n))) ≈-refl)

  ^ᴿ-cong : ∀ {x y} n → x ≈ₚ y → x ^ᴿ n ≈ₚ y ^ᴿ n
  ^ᴿ-cong zero e = ≈-refl
  ^ᴿ-cong (suc n) e = *-cong e (^ᴿ-cong n e)

  frob : ∀ f → pow f (suc m) ≈ₚ compose f (pow X (suc m))
  frob [] = zero-* {[]} (pow [] m) ≈-refl
  frob (c ∷ p) =
    ≈-trans (≈-sym (^≈powR (c ∷ p) (suc m)))
    (≈-trans (^ᴿ-cong (suc m) (cons-decompose c p))
    (≈-trans (BV.binomial-vanishing polyRing m vanR (const c) (X *ₚ p))
    (+-cong {const c ^ᴿ suc m} {const c}
       (≈-trans (^≈powR (const c) (suc m)) (≈-trans (const-pow c (suc m)) (cons-cong (fix c) ≈-refl)))
       (≈-trans (RExp.^-distrib-* X p (suc m))
         (*-cong {X RExp.^ suc m} {pow X (suc m)} (^≈powR′ X (suc m))
           (≈-trans (^≈powR′ p (suc m)) (frob p)))))))

  frobenius-poly : ∀ f → pow f (suc m) ≈ₚ compose f (pow X (suc m))
  frobenius-poly = frob
