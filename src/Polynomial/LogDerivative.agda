{-# OPTIONS --safe --without-K #-}
-- Logarithmic derivatives of formal power series, truncated at degree N.
--
-- A power series modulo Tᴺ is a polynomial up to `_≈[ N ]_` (`Polynomial.ListTruncated`). `LogD s a` says
--     T·s′ ≡ s·a   (mod Tᴺ),
-- that is, a = T·s′/s when s is invertible. No coefficient is divided.
--   `logD-one`, `logD-*`, `logD-power`: products become sums;
--   `logD-unique`: a is determined by s when s(0) = 1;
--   `logD-determines`: s(0) and a determine s, when a(0) = 0 and the multiples (n+1)× are injective;
--   `logD-poly`: a polynomial P with P(0) = 1 has logarithmic derivative −Σ aₙTⁿ, aₙ the power sums of
--     `Polynomial.PowerSumRecursion`;
--   `logD-rational`: if Z·Q ≡ P with P(0) = Q(0) = 1 and T·Z′ ≡ Z·A, then aₙ(P) + Aₙ = aₙ(Q) for n < N;
--   `geometric`, `logD-geometric`: Σ_j T^{dj} = 1/(1 − T^d) has logarithmic derivative d·T^d/(1 − T^d), d ≥ 1.
-- Reference: R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., 2012, §1.1 (formal power series) and
--   §4.7 (the identity Σ_n a_n x^n = −x·Q′(x)/Q(x)), https://math.mit.edu/~rstan/ec/ec1.pdf.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.LogDerivative {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; _<_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; _∣?_; _∣0; ∣m∣n⇒∣m+n; ∣m+n∣m⇒∣n; ∣-refl; ∣⇒≤)
open import Data.List.Base using (List; []; _∷_)
import Data.Empty
import Data.Sum.Base
import Polynomial.LogDerivativeRing
import Polynomial.PowerSumRecursion
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation using (contradiction)
import Relation.Binary.PropositionalEquality.Core as ≡
open import Polynomial.ListRing R
  using (Poly; coeff; const; _+ₚ_; _*ₚ_; -ₚ_; _·_; hd; tl; coeffs; at; _≈ₚ_; coeff-+; coeff-neg; coeff-·; coeff-tl;
         coeff-*-cons; split; shift-*; *-const; polyRing)
import Polynomial.ListRing R as L
open import Polynomial.ListTruncated R
open import Polynomial.PowerSumRecursion R using (θ; coeff-θ; θ-*; powerSum; logDerivative; ⊛-coeff)
open CommutativeRing R hiding (zero)
open import Algebra.Properties.Ring ring using (-0#≈0#; -‿distribʳ-*)
import Algebra.Properties.Group +-group as Group
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_; ×-congʳ)
open import Algebra.Properties.Semiring.Mult semiring using (×-assoc-*)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Interchange
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

------------------------------------------------------------------------
-- Series with given coefficients below N.

series : ℕ → (ℕ → Carrier) → Poly
series zero f = []
series (suc N) f = f 0 ∷ series N (λ n → f (suc n))

coeff-series : ∀ N f n → n < N → coeff (series N f) n ≈ f n
coeff-series (suc N) f zero _ = refl
coeff-series (suc N) f (suc n) (s≤s n<N) = coeff-series N (λ m → f (suc m)) n n<N

------------------------------------------------------------------------
-- The monomial Tᵈ.

shift : ℕ → Poly → Poly
shift zero p = p
shift (suc d) p = 0# ∷ shift d p

coeff-shift-below : ∀ d p n → n < d → coeff (shift d p) n ≈ 0#
coeff-shift-below (suc d) p zero _ = refl
coeff-shift-below (suc d) p (suc n) (s≤s n<d) = coeff-shift-below d p n n<d

coeff-shift-above : ∀ d p n → d ≤ n → coeff (shift d p) n ≈ coeff p (n ∸ d)
coeff-shift-above zero p n _ = refl
coeff-shift-above (suc d) p (suc n) (s≤s d≤n) = coeff-shift-above d p n d≤n

private
  cons-cong : ∀ {p q} → p ≈ₚ q → (0# ∷ p) ≈ₚ (0# ∷ q)
  cons-cong {p} {q} e = coeffs λ { zero → refl ; (suc n) → at e n }

Xpow-* : ∀ d p → Xpow d *ₚ p ≈ₚ shift d p
Xpow-* zero p = L.*-identityˡ p
Xpow-* (suc d) p = L.≈-trans (shift-* (Xpow d) p) (cons-cong (Xpow-* d p))

private
  coeff-const-* : ∀ a p n → coeff (const a *ₚ p) n ≈ a * coeff p n
  coeff-const-* a p n = trans (at (L.≈-trans (L.*-comm (const a) p) (*-const p a)) n) (coeff-· a p n)

×1-* : ∀ n x → (n × 1#) * x ≈ n × x
×1-* n x = trans (×-assoc-* n 1# x) (×-congʳ n (*-identityˡ x))

θ-Xpow : ∀ d → θ (Xpow d) ≈ₚ const (d × 1#) *ₚ Xpow d
θ-Xpow d = coeffs λ n → trans (coeff-θ (Xpow d) n) (trans (go d n)
  (sym (coeff-const-* (d × 1#) (Xpow d) n)))
  where
  off : ∀ d n → ≡._≢_ n d → coeff (Xpow d) n ≈ 0#
  off zero zero ne = contradiction ≡.refl ne
  off zero (suc n) ne = refl
  off (suc d) zero ne = refl
  off (suc d) (suc n) ne = off d n (λ e → ne (≡.cong suc e))
  zeros : ∀ n → n × 0# ≈ 0#
  zeros zero = refl
  zeros (suc n) = trans (+-identityˡ _) (zeros n)
  go : ∀ d n → n × coeff (Xpow d) n ≈ (d × 1#) * coeff (Xpow d) n
  go d n with n NP.≟ d
  ... | yes ≡.refl = sym (×1-* n _)
  ... | no ne = trans (×-congʳ n (off d n ne))
    (trans (zeros n) (sym (trans (*-congˡ (off d n ne)) (zeroʳ _))))

------------------------------------------------------------------------
-- The logarithmic derivative T·d/dT modulo Tᴺ.

module Truncation (N : ℕ) where

  private module T = CommutativeRing (truncated N)

  θ-cong′ : ∀ {p q} → p ≈[ N ] q → θ p ≈[ N ] θ q
  θ-cong′ {p} {q} e = agree λ n n<N →
    trans (coeff-θ p n) (trans (×-congʳ n (low e n n<N)) (sym (coeff-θ q n)))

  θ-one : θ (const 1#) ≈ₚ []
  θ-one = coeffs λ { zero → refl ; (suc n) → refl }

  open Polynomial.LogDerivativeRing.Derivation (truncated N) θ θ-cong′
    (λ x y → lift (Polynomial.PowerSumRecursion.θ-+ R x y)) (λ x y → lift (θ-* x y)) (lift θ-one)
    public renaming (logD-geometric to logD-geometric-fixed)

  power : Poly → ℕ → Poly
  power s zero = const 1#
  power s (suc m) = s *ₚ power s m

  multiple : ℕ → Poly → Poly
  multiple zero a = []
  multiple (suc m) a = a +ₚ multiple m a

  logD-power : ∀ {s a} m → LogD s a → LogD (power s m) (multiple m a)
  logD-power zero l = logD-one
  logD-power (suc m) l = logD-* l (logD-power m l)

  coeff-multiple : ∀ m a n → coeff (multiple m a) n ≈ m × coeff a n
  coeff-multiple zero a n = refl
  coeff-multiple (suc m) a n = trans (coeff-+ a (multiple m a) n) (+-congˡ (coeff-multiple m a n))

  -- Division by a series with constant coefficient 1.
  cancel : ∀ s a b → hd s ≈ 1# → s *ₚ a ≈[ N ] s *ₚ b → a ≈[ N ] b
  cancel s a b h e = agree λ n n<N → low (below (suc n) n<N) n (NP.n<1+n n)
    where
    unit : ∀ x → hd s * x ≈ x
    unit x = trans (*-congʳ h) (*-identityˡ x)

    expand : ∀ p n → coeff (s *ₚ p) n ≈ coeff p n + coeff (0# ∷ tl s *ₚ p) n
    expand p n = trans (at (L.*-congˡ p (split s)) n)
      (trans (coeff-*-cons (hd s) (tl s) p n) (+-congʳ (unit _)))

    tail : ∀ n → a ≈[ n ] b → coeff (0# ∷ tl s *ₚ a) n ≈ coeff (0# ∷ tl s *ₚ b) n
    tail zero _ = refl
    tail (suc n) f = low (*-cong′ (suc n) {tl s} {tl s} {a} {b} refl′ f) n (NP.n<1+n n)

    below : ∀ k → k ≤ N → a ≈[ k ] b
    below zero _ = agree λ _ ()
    below (suc k) k<N = agree λ i i<sk → pick i (NP.m≤n⇒m<n∨m≡n (NP.≤-pred i<sk))
      where
      ih : a ≈[ k ] b
      ih = below k (NP.<⇒≤ k<N)
      top : coeff a k ≈ coeff b k
      top = Group.∙-cancelʳ (coeff (0# ∷ tl s *ₚ b) k) _ _
        (trans (+-congˡ (sym (tail k ih))) (trans (sym (expand a k)) (trans (low e k k<N) (expand b k))))
      pick : ∀ i → i < k Data.Sum.Base.⊎ i ≡.≡ k → coeff a i ≈ coeff b i
      pick i (Data.Sum.Base.inj₁ i<k) = low ih i i<k
      pick i (Data.Sum.Base.inj₂ ≡.refl) = top

  logD-unique : ∀ {s a b} → hd s ≈ 1# → LogD s a → LogD s b → a ≈[ N ] b
  logD-unique {s} {a} {b} h la lb = cancel s a b h (trans′ (sym′ la) lb)

  -- n·sₙ = Σ_{k} a_k s_{n−k}: the coefficients of s satisfy a recurrence with coefficients a.
  logD-recurrence : ∀ {s a} → LogD s a → ∀ n → n < N → n × coeff s n ≈ coeff (s *ₚ a) n
  logD-recurrence {s} l n n<N = trans (sym (coeff-θ s n)) (low l n n<N)

  logD-determines : (∀ n x y → suc n × x ≈ suc n × y → x ≈ y) →
    ∀ {s t a} → coeff a 0 ≈ 0# → LogD s a → LogD t a → coeff s 0 ≈ coeff t 0 → s ≈[ N ] t
  logD-determines inj {s} {t} {a} a0 ls lt e0 = below N NP.≤-refl
    where
    hd-a : hd a ≈ 0#
    hd-a = trans (sym (at (split a) 0)) a0

    drop : ∀ u n → coeff (u *ₚ a) (suc n) ≈ coeff (tl a *ₚ u) n
    drop u n = trans (at (L.≈-trans (L.*-comm u a) (L.*-congˡ u (split a))) (suc n))
      (trans (coeff-*-cons (hd a) (tl a) u (suc n))
        (trans (+-congʳ (trans (*-congʳ hd-a) (zeroˡ _))) (+-identityˡ _)))

    below : ∀ k → k ≤ N → s ≈[ k ] t
    below zero _ = agree λ _ ()
    below (suc k) k<N = agree λ i i<sk → pick i (NP.m≤n⇒m<n∨m≡n (NP.≤-pred i<sk))
      where
      ih : s ≈[ k ] t
      ih = below k (NP.<⇒≤ k<N)
      top : ∀ n → n ≡.≡ k → coeff s n ≈ coeff t n
      top zero _ = e0
      top (suc n) ≡.refl = inj n _ _ (trans (logD-recurrence ls (suc n) k<N)
        (trans (drop s n) (trans (low (*-cong′ (suc n) {tl a} {tl a} {s} {t} refl′ ih) n (NP.n<1+n n))
          (trans (sym (drop t n)) (sym (logD-recurrence lt (suc n) k<N))))))
      pick : ∀ i → i < k Data.Sum.Base.⊎ i ≡.≡ k → coeff s i ≈ coeff t i
      pick i (Data.Sum.Base.inj₁ i<k) = low ih i i<k
      pick i (Data.Sum.Base.inj₂ i≡k) = top i i≡k

  -- Σ_{n<N} aₙ(p)·Tⁿ.
  powerSums : Poly → Poly
  powerSums p = series N (powerSum p)

  logD-poly : ∀ p → hd p ≈ 1# → LogD p (-ₚ powerSums p)
  logD-poly p h = agree λ n n<N → sym (begin
    coeff (p *ₚ (-ₚ powerSums p)) n                ≈⟨ at (L.*-neg p (powerSums p)) n ⟩
    coeff (-ₚ (p *ₚ powerSums p)) n                ≈⟨ coeff-neg (p *ₚ powerSums p) n ⟩
    - coeff (p *ₚ powerSums p) n                   ≈⟨ -‿cong (product n n<N) ⟩
    - (- coeff (θ p) n)                            ≈⟨ ⁻¹-involutive _ ⟩
    coeff (θ p) n                                  ∎)
    where
    open SetoidReasoning setoid
    open import Algebra.Properties.Group +-group using (⁻¹-involutive)
    product : ∀ n → n < N → coeff (p *ₚ powerSums p) n ≈ - coeff (θ p) n
    product n n<N = trans (sym (⊛-coeff p (powerSums p) n))
      (trans (Polynomial.PowerSumRecursion.⊛-local R p n
               (λ m m≤n → coeff-series N (powerSum p) m (NP.≤-<-trans m≤n n<N)))
             (logDerivative p h n))

  logD-rational : ∀ {z p q a} → hd p ≈ 1# → hd q ≈ 1# → z *ₚ q ≈[ N ] p → LogD z a →
    ∀ n → n < N → powerSum p n + coeff a n ≈ powerSum q n
  logD-rational {z} {p} {q} {a} hp hq e lz n n<N = begin
    powerSum p n + coeff a n                                      ≈⟨ +-congˡ (sym (+-identityʳ _)) ⟩
    powerSum p n + (coeff a n + 0#)                               ≈⟨ +-congˡ (+-congˡ (sym (-‿inverseˡ _))) ⟩
    powerSum p n + (coeff a n + (- powerSum q n + powerSum q n))  ≈⟨ +-congˡ (sym (+-assoc _ _ _)) ⟩
    powerSum p n + ((coeff a n + - powerSum q n) + powerSum q n)  ≈⟨ +-congˡ (+-congʳ step) ⟩
    powerSum p n + (- powerSum p n + powerSum q n)                ≈⟨ sym (+-assoc _ _ _) ⟩
    (powerSum p n + - powerSum p n) + powerSum q n                ≈⟨ +-congʳ (-‿inverseʳ _) ⟩
    0# + powerSum q n                                             ≈⟨ +-identityˡ _ ⟩
    powerSum q n                                                  ∎
    where
    open SetoidReasoning setoid
    sum≈ : a +ₚ (-ₚ powerSums q) ≈[ N ] -ₚ powerSums p
    sum≈ = logD-unique {p} {a +ₚ (-ₚ powerSums q)} { -ₚ powerSums p} hp
      (logD-cong {z *ₚ q} {p} {a +ₚ (-ₚ powerSums q)} e refl′ (logD-* {z} {q} {a} { -ₚ powerSums q} lz (logD-poly q hq)))
      (logD-poly p hp)
    coeff-neg-sums : ∀ r → coeff (-ₚ powerSums r) n ≈ - powerSum r n
    coeff-neg-sums r = trans (coeff-neg (powerSums r) n) (-‿cong (coeff-series N (powerSum r) n n<N))
    step : coeff a n + - powerSum q n ≈ - powerSum p n
    step = trans (+-congˡ (sym (coeff-neg-sums q)))
      (trans (sym (coeff-+ a (-ₚ powerSums q) n)) (trans (low sum≈ n n<N) (coeff-neg-sums p)))

  ----------------------------------------------------------------------
  -- The geometric series.

  indicator : ∀ {P : Set} → Dec P → Carrier
  indicator (yes _) = 1#
  indicator (no _) = 0#

  geometric : ℕ → Poly
  geometric d = series N (λ n → indicator (d ∣? n))

  geometric-fixed : ∀ d .{{_ : NonZero d}} → geometric d ≈[ N ] const 1# +ₚ Xpow d *ₚ geometric d
  geometric-fixed d@(suc d′) = agree λ n n<N → trans (coeff-series N _ n n<N)
    (sym (trans (coeff-+ (const 1#) (Xpow d *ₚ geometric d) n)
      (trans (+-congˡ (at (Xpow-* d (geometric d)) n)) (split-at n n<N))))
    where
    split-at : ∀ n → n < N → coeff (const 1#) n + coeff (shift d (geometric d)) n ≈ indicator (d ∣? n)
    split-at zero _ = trans (+-identityʳ 1#) (sym (yes1 (d ∣? 0) (d ∣0)))
      where
      yes1 : ∀ {P : Set} (x : Dec P) → P → indicator x ≈ 1#
      yes1 (yes _) _ = refl
      yes1 (no ¬p) p = contradiction p ¬p
    split-at (suc n) n<N = trans (+-identityˡ _) (by (d NP.≤? suc n))
      where
      iff : ∀ {P Q : Set} (x : Dec P) (y : Dec Q) → (P → Q) → (Q → P) → indicator x ≈ indicator y
      iff (yes _) (yes _) _ _ = refl
      iff (yes p) (no ¬q) f _ = contradiction (f p) ¬q
      iff (no ¬p) (yes q) _ g = contradiction (g q) ¬p
      iff (no _) (no _) _ _ = refl
      no0 : ∀ {P : Set} (x : Dec P) → (P → Data.Empty.⊥) → 0# ≈ indicator x
      no0 (yes p) ¬p = contradiction p ¬p
      no0 (no _) _ = refl
      by : Dec (d ≤ suc n) → coeff (shift d (geometric d)) (suc n) ≈ indicator (d ∣? suc n)
      by (no d≰) = trans (coeff-shift-below d (geometric d) (suc n) (NP.≰⇒> d≰))
        (no0 (d ∣? suc n) λ d∣ → d≰ (∣⇒≤ d∣))
      by (yes d≤) = trans (coeff-shift-above d (geometric d) (suc n) d≤)
        (trans (coeff-series N _ (suc n ∸ d) (NP.≤-<-trans (NP.m∸n≤m (suc n) d) n<N))
          (iff (d ∣? (suc n ∸ d)) (d ∣? suc n)
            (λ p → ≡.subst (d ∣_) (NP.m+[n∸m]≡n d≤) (∣m∣n⇒∣m+n ∣-refl p))
            (λ p → ∣m+n∣m⇒∣n (≡.subst (d ∣_) (≡.sym (NP.m+[n∸m]≡n d≤)) p) ∣-refl)))

  -- The logarithmic derivative d·Tᵈ/(1 − Tᵈ) of 1/(1 − Tᵈ).
  lambert : ℕ → Poly
  lambert d = const (d × 1#) *ₚ (Xpow d *ₚ geometric d)

  logD-geometric : ∀ d .{{_ : NonZero d}} → LogD (geometric d) (lambert d)
  logD-geometric d = logD-geometric-fixed {geometric d} {Xpow d} {const (d × 1#)}
    (geometric-fixed d) (lift (θ-Xpow d))
