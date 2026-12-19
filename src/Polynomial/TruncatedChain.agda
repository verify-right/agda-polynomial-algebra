{-# OPTIONS --safe --without-K #-}
-- The truncated series ring K[X]/(Xⁿ) over a field K is a chain ring.
--
-- For polynomials p, q (coefficient lists) over a field K with decidable equality, one divides the other modulo Xⁿ:
--     `total n p q : (∃ x. q ≈[n] p·x) ⊎ (∃ x. p ≈[n] q·x)`.
-- Proof. Write p = a + X·r with a = p₀. If a ≠ 0, p is a unit modulo Xⁿ (`unit`): if q is an inverse modulo Xⁿ
-- then c − c·X·r·q is an inverse modulo Xⁿ⁺¹, where c = a⁻¹, because
--     p·(c − c·X·r·q) − 1 = −c·X·r·(p·q − 1) + (a·c − 1),
-- and X·(anything ≈ 0 mod Xⁿ) ≈ 0 mod Xⁿ⁺¹. So a unit divides everything. If both leading coefficients are 0 then
-- p = X·p′ and q = X·q′; by induction p′ and q′ are comparable modulo Xⁿ, hence p and q modulo Xⁿ⁺¹.
-- Consequence: the ideals of K[X]/(Xⁿ) form a chain, so `Algebra.ChainSmith` (agda-linear-algebra) applies.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV §9 (truncated power series) and Chapter II
-- (principal ideal rings); here a direct constructive argument with the inverse computed by induction on n.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _<_)
import Relation.Binary.PropositionalEquality as PE
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
import Data.Integer.Base
open import Data.Product.Base using (∃; _,_; Σ; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (Dec)
module Polynomial.TruncatedChain {c ℓ} (R : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ R a (CommutativeRing.0# R)) → ∃ λ b → CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.1# R))
  where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; 1#; refl; sym; trans; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)
import Polynomial.ListRing R as B
open B using (Poly; coeff; hd; tl; split; const; _+ₚ_; _*ₚ_; -ₚ_; _≈ₚ_; coeffs; at; coeff-*-cons; coeff-+; coeff-tl)
import Data.Nat.Properties as NP
open import Polynomial.ListTruncated R using (Xpow; _≈[_]_; agree; low; truncated; refl′; sym′; trans′; lift; *-cong′; +-cong′; neg-cong′)

X : Poly
X = 0# ∷ 1# ∷ []

-- 0 ∷ e is X·e
shiftX : ∀ e → (0# ∷ e) ≈ₚ (X *ₚ e)
shiftX e = coeffs go
  where
  go : ∀ i → coeff (0# ∷ e) i ≈ coeff (X *ₚ e) i
  go i = sym (trans (coeff-*-cons 0# (1# ∷ []) e i) (trans (+ᴿ-cong (zeroˡ (coeff e i)) refl) (trans (+-identityˡ _) (inner i))))
    where
    inner : ∀ i → coeff (0# ∷ ((1# ∷ []) *ₚ e)) i ≈ coeff (0# ∷ e) i
    inner zero = refl
    inner (suc j) = at (B.*-identityˡ e) j

-- a ∷ r is a + X·r
decomp : ∀ a r → (a ∷ r) ≈ₚ (const a +ₚ (X *ₚ r))
decomp a r = coeffs go
  where
  go : ∀ i → coeff (a ∷ r) i ≈ coeff (const a +ₚ (X *ₚ r)) i
  go i = sym (trans (coeff-+ (const a) (X *ₚ r) i) (trans (+ᴿ-cong refl (sym (at (shiftX r) i))) (sh i)))
    where
    sh : ∀ i → coeff (const a) i + coeff (0# ∷ r) i ≈ coeff (a ∷ r) i
    sh zero = +-identityʳ a
    sh (suc j) = +-identityˡ (coeff r j)

-- X·(≈ 0 mod Xⁿ) ≈ 0 mod Xⁿ⁺¹
shift-zero : ∀ n e → e ≈[ n ] [] → (X *ₚ e) ≈[ suc n ] []
shift-zero n e h = agree go
  where
  go : ∀ i → i < suc n → coeff (X *ₚ e) i ≈ coeff [] i
  go i lt = trans (sym (at (shiftX e) i)) (go′ i lt)
    where
    go′ : ∀ i → i < suc n → coeff (0# ∷ e) i ≈ coeff [] i
    go′ zero _ = refl
    go′ (suc j) (s≤s lt) = low h j lt

const-* : ∀ a c → (const a *ₚ const c) ≈ₚ const (a * c)
const-* a c = coeffs go
  where
  go : ∀ i → coeff (const a *ₚ const c) i ≈ coeff (const (a * c)) i
  go zero = trans (coeff-*-cons a [] (const c) zero) (trans (+ᴿ-cong (*ᴿ-cong refl refl) refl) (+-identityʳ (a * c)))
  go (suc j) = trans (coeff-*-cons a [] (const c) (suc j)) (trans (+ᴿ-cong (zeroʳ a) refl) (trans (+-identityˡ _) refl))

------------------------------------------------------------------------
-- Units: a series with nonzero constant term is invertible modulo Xⁿ.

weaken : ∀ {n p q} → p ≈[ suc n ] q → p ≈[ n ] q
weaken h = agree λ i lt → low h i (NP.m<n⇒m<1+n lt)

-- Anything times a series that vanishes modulo Xⁿ vanishes modulo Xⁿ.
scale-zero : ∀ n x e → e ≈[ n ] [] → (x *ₚ e) ≈[ n ] []
scale-zero n x e h = trans′ (*-cong′ n (refl′ {n} {x}) h) (lift (B.*-zeroʳ x))

-- 1 + (−1) and −0 as lists.
inv-one : (const 1# +ₚ -ₚ const 1#) ≈ₚ []
inv-one = B.-ₚ-inverseʳ (const 1#)

const-cong : ∀ {x y} → x ≈ y → const x ≈ₚ const y
const-cong {x} {y} e = coeffs go
  where go : ∀ i → coeff (const x) i ≈ coeff (const y) i
        go zero = e
        go (suc j) = refl

-- One inversion step: from p·q ≈ 1 (mod Xⁿ) to p·q′ ≈ 1 (mod Xⁿ⁺¹) with q′ = c·(1 − X·r·q).
module _ (n : ℕ) where
  open import Polynomial.IntegerSolver (truncated (suc n)) using (solve; _:=_; _:+_; _:*_; :-_; con)
  open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid (truncated (suc n)))

  unit-step : ∀ a c r q → a * c ≈ 1# → ((a ∷ r) *ₚ q) ≈[ n ] const 1# →
    ((a ∷ r) *ₚ (const c *ₚ (const 1# +ₚ -ₚ (X *ₚ (r *ₚ q))))) ≈[ suc n ] const 1#
  unit-step a c r q ac≈1 pq≈1 = begin
    (a ∷ r) *ₚ q′                              ≈⟨ *-cong′ (suc n) (lift (decomp a r)) (refl′ {suc n} {q′}) ⟩
    (A +ₚ (X *ₚ r)) *ₚ q′                      ≈⟨ identity ⟩
    (const 1# +ₚ -ₚ N) +ₚ AC-1                 ≈⟨ +-cong′ (+-cong′ (refl′ {suc n} {const 1#}) (neg-cong′ N≈0)) ac-1≈0 ⟩
    (const 1# +ₚ -ₚ []) +ₚ []                  ≈⟨ lift (B.≈-trans (B.+-identityʳₚ _) (B.+-identityʳₚ (const 1#))) ⟩
    const 1#                                   ∎
    where
    A = const a
    C = const c
    q′ = const c *ₚ (const 1# +ₚ -ₚ (X *ₚ (r *ₚ q)))
    E = ((A +ₚ (X *ₚ r)) *ₚ q) +ₚ -ₚ (const 1#)
    N = X *ₚ (C *ₚ (r *ₚ E))
    AC-1 = (A *ₚ C) +ₚ -ₚ (const 1#)
    identity : ((A +ₚ (X *ₚ r)) *ₚ q′) ≈[ suc n ] ((const 1# +ₚ -ₚ N) +ₚ AC-1)
    identity = solve 5 (λ A X r C q →
      (A :+ X :* r) :* (C :* (con (Data.Integer.Base.+ 1) :+ :- (X :* (r :* q)))) :=
      ((con (Data.Integer.Base.+ 1) :+ :- (X :* (C :* (r :* ((A :+ X :* r) :* q :+ :- (con (Data.Integer.Base.+ 1))))))) :+ (A :* C :+ :- (con (Data.Integer.Base.+ 1)))))
      (refl′ {suc n} ) A X r C q
    E≈0 : E ≈[ n ] []
    E≈0 = trans′ (+-cong′ (trans′ (weaken (*-cong′ (suc n) (sym′ (lift (decomp a r))) (refl′ {suc n} {q}))) pq≈1) (refl′ {n} { -ₚ const 1# })) (lift inv-one)
    N≈0 : N ≈[ suc n ] []
    N≈0 = shift-zero n (C *ₚ (r *ₚ E)) (scale-zero n C (r *ₚ E) (scale-zero n r E E≈0))
    ac-1≈0 : AC-1 ≈[ suc n ] []
    ac-1≈0 = trans′ (+-cong′ (trans′ (lift (const-* a c)) (lift (const-cong ac≈1))) (refl′ {suc n} { -ₚ const 1# })) (lift inv-one)

unit : ∀ n p → ¬ (hd p ≈ 0#) → ∃ λ q → (p *ₚ q) ≈[ n ] const 1#
unit zero p nz = [] , agree λ i ()
unit (suc n) p nz with inv (hd p) nz | unit n p nz
... | c , ac | q , pq = q′ , trans′ (*-cong′ (suc n) (lift (split p)) (refl′ {suc n} {q′}))
                                  (unit-step n (hd p) c (tl p) q ac
                                     (trans′ (weaken (*-cong′ (suc n) (lift (B.≈-sym (split p))) (refl′ {suc n} {q}))) pq))
  where q′ = const c *ₚ (const 1# +ₚ -ₚ (X *ₚ (tl p *ₚ q)))

-- A unit divides everything.
unit-div : ∀ n {p u} q → (p *ₚ u) ≈[ n ] const 1# → q ≈[ n ] (p *ₚ (u *ₚ q))
unit-div n {p} {u} q h = trans′ (lift (B.≈-sym (B.*-identityˡ q)))
  (trans′ (*-cong′ n (sym′ h) (refl′ {n} {q})) (lift (B.*-assoc p u q)))

-- A series with zero constant term is X times its tail.
cons0 : ∀ p → hd p ≈ 0# → p ≈ₚ (X *ₚ tl p)
cons0 p z = B.≈-trans (B.≈-trans (split p) (coeffs go)) (shiftX (tl p))
  where
  go : ∀ i → coeff (hd p ∷ tl p) i ≈ coeff (0# ∷ tl p) i
  go zero = z
  go (suc j) = refl

shift-cong : ∀ n {e f} → e ≈[ n ] f → (X *ₚ e) ≈[ suc n ] (X *ₚ f)
shift-cong n {e} {f} h = trans′ (lift (B.≈-sym (shiftX e))) (trans′ (agree go) (lift (shiftX f)))
  where
  go : ∀ i → i < suc n → coeff (0# ∷ e) i ≈ coeff (0# ∷ f) i
  go zero _ = refl
  go (suc j) (s≤s lt) = low h j lt


------------------------------------------------------------------------
-- Any two series are comparable under divisibility.

Div : ℕ → Poly → Poly → Set _
Div n p q = ∃ λ x → q ≈[ n ] (p *ₚ x)

e₃ : ∀ n p x → (X *ₚ (p *ₚ x)) ≈[ n ] ((X *ₚ p) *ₚ x)
e₃ n p x = lift (B.≈-sym (B.*-assoc X p x))

e₁ : ∀ n q → hd q ≈ 0# → q ≈[ suc n ] (X *ₚ tl q)
e₁ n q zq = lift (cons0 q zq)

e₄ : ∀ n p x → hd p ≈ 0# → ((X *ₚ tl p) *ₚ x) ≈[ suc n ] (p *ₚ x)
e₄ n p x zp = *-cong′ (suc n) (lift (B.≈-sym (cons0 p zp))) (refl′ {suc n} {x})

lift-div : ∀ n p q → hd p ≈ 0# → hd q ≈ 0# → Div n (tl p) (tl q) → Div (suc n) p q
lift-div n p q zp zq (x , h) = x ,
  trans′ {suc n} {q} {X *ₚ tl q} {p *ₚ x} (e₁ n q zq)
    (trans′ {suc n} {X *ₚ tl q} {(X *ₚ tl p) *ₚ x} {p *ₚ x}
       (trans′ {suc n} {X *ₚ tl q} {X *ₚ (tl p *ₚ x)} {(X *ₚ tl p) *ₚ x} (shift-cong n h) (e₃ (suc n) (tl p) x))
       (e₄ n p x zp))

unit-case : ∀ n p q → ¬ (hd p ≈ 0#) → Div (suc n) p q
unit-case n p q nz = u *ₚ q , unit-div (suc n) {p} {u} q (proj₂ w)
  where
  w = unit (suc n) p nz
  u = proj₁ w

total : ∀ n p q → Div n p q ⊎ Div n q p
total zero p q = inj₁ ([] , agree λ i ())
total (suc n) p q with zero? (hd p)
... | no nzp = inj₁ (unit-case n p q nzp)
... | yes zp with zero? (hd q)
...   | no nzq = inj₂ (unit-case n q p nzq)
...   | yes zq with total n (tl p) (tl q)
...     | inj₁ d = inj₁ (lift-div n p q zp zq d)
...     | inj₂ d = inj₂ (lift-div n q p zq zp d)

------------------------------------------------------------------------
-- The valuation: the index of the first nonzero coefficient, or n if there is none.

val : ℕ → Poly → ℕ
val zero p = zero
val (suc n) p with zero? (hd p)
... | no _ = zero
... | yes _ = suc (val n (tl p))

val≤ : ∀ n p → val n p ℕ.≤ n
val≤ zero p = z≤n
val≤ (suc n) p with zero? (hd p)
... | no _ = z≤n
... | yes _ = s≤s (val≤ n (tl p))

-- A smaller valuation means divisibility modulo Xⁿ.
val-div : ∀ n p q → val n p ℕ.≤ val n q → Div n p q
val-div zero p q _ = [] , agree λ i ()
val-div (suc n) p q le with zero? (hd p)
... | no nzp = unit-case n p q nzp
... | yes zp with zero? (hd q)
...   | no _ = ⊥-elim (absurd le)
  where absurd : ∀ {m} → suc m ℕ.≤ zero → ⊥
        absurd ()
...   | yes zq = lift-div n p q zp zq (val-div n (tl p) (tl q) (ℕ.s≤s⁻¹ le))

-- If p = X·p′ divides q modulo Xⁿ⁺¹, then q = X·q′ and p′ divides q′ modulo Xⁿ.
div-tl : ∀ n p q → hd p ≈ 0# → Div (suc n) p q → (hd q ≈ 0#) × Div n (tl p) (tl q)
div-tl n p q zp (x , h) = hq , x , agree tailq
  where
  px : (p *ₚ x) ≈ₚ (0# ∷ (tl p *ₚ x))
  px = B.≈-trans (B.*-congˡ x (cons0 p zp)) (B.≈-trans (B.*-assoc X (tl p) x) (B.≈-sym (shiftX (tl p *ₚ x))))
  hq : hd q ≈ 0#
  hq = trans (low h 0 (s≤s z≤n)) (at px 0)
  tailq : ∀ i → i < n → coeff (tl q) i ≈ coeff (tl p *ₚ x) i
  tailq i lt = trans (coeff-tl q i) (trans (low h (suc i) (s≤s lt)) (at px (suc i)))

val-div⁻ : ∀ n p q → Div n p q → val n p ℕ.≤ val n q
val-div⁻ zero p q _ = z≤n
val-div⁻ (suc n) p q d with zero? (hd p)
... | no _ = z≤n
... | yes zp with div-tl n p q zp d
...   | zq , d′ with zero? (hd q)
...     | yes _ = s≤s (val-div⁻ n (tl p) (tl q) d′)
...     | no nzq = ⊥-elim (nzq zq)

------------------------------------------------------------------------
-- The monomials outside a principal ideal.
-- Xᵏ ∈ (a) modulo Xⁿ exactly when val a ≤ k; so the monomials Xᵏ (k < n) not in (a) are those with k < val a.
-- These val a monomials span R/(a) over K (not proved here); this module proves the membership criterion.

val-Xpow : ¬ (1# ≈ 0#) → ∀ n k → k < n → val n (Xpow k) PE.≡ k
val-Xpow nz1 zero k ()
val-Xpow nz1 (suc n) zero lt with zero? 1#
... | yes e = ⊥-elim (nz1 e)
... | no _ = PE.refl
val-Xpow nz1 (suc n) (suc k) (s≤s lt) with zero? 0#
... | yes _ = PE.cong suc (val-Xpow nz1 n k lt)
... | no nz = ⊥-elim (nz refl)

-- Xᵏ lies in the ideal (a) mod Xⁿ iff val a ≤ k.
monomial-in-ideal : (nz1 : ¬ (1# ≈ 0#)) → ∀ n a k → k < n → Div n a (Xpow k) → val n a ℕ.≤ k
monomial-in-ideal nz1 n a k lt d = PE.subst (val n a ℕ.≤_) (val-Xpow nz1 n k lt) (val-div⁻ n a (Xpow k) d)

ideal-contains-monomial : (nz1 : ¬ (1# ≈ 0#)) → ∀ n a k → k < n → val n a ℕ.≤ k → Div n a (Xpow k)
ideal-contains-monomial nz1 n a k lt le = val-div n a (Xpow k) (PE.subst (val n a ℕ.≤_) (PE.sym (val-Xpow nz1 n k lt)) le)

-- Counting the monomials X⁰,…,X^(m−1) (m ≤ n) that are not in the ideal (a): the count is min (val a) m.
module _ (nz1 : ¬ (1# ≈ 0#)) (n : ℕ) (a : Poly) where
  open import Relation.Nullary.Decidable using (map′)

  mem? : ∀ k → k < n → Dec (Div n a (Xpow k))
  mem? k lt = map′ (ideal-contains-monomial nz1 n a k lt) (monomial-in-ideal nz1 n a k lt) (val n a NP.≤? k)

  outside : ∀ m → m ℕ.≤ n → ℕ
  outside zero _ = zero
  outside (suc m) le with mem? m le
  ... | yes _ = outside m (NP.<⇒≤ le)
  ... | no _ = suc (outside m (NP.<⇒≤ le))

  outside≡ : ∀ m (le : m ℕ.≤ n) → outside m le PE.≡ val n a ℕ.⊓ m
  outside≡ zero _ = PE.sym (NP.⊓-zeroʳ (val n a))
  outside≡ (suc m) le with mem? m le
  ... | yes d = PE.trans (outside≡ m (NP.<⇒≤ le)) (PE.sym (⊓-suc-≤ (monomial-in-ideal nz1 n a m le d)))
    where
    ⊓-suc-≤ : ∀ {v} → v ℕ.≤ m → v ℕ.⊓ suc m PE.≡ v ℕ.⊓ m
    ⊓-suc-≤ h = PE.trans (NP.m≤n⇒m⊓n≡m (NP.≤-trans h (NP.n≤1+n m))) (PE.sym (NP.m≤n⇒m⊓n≡m h))
  ... | no nd = PE.trans (PE.cong suc (outside≡ m (NP.<⇒≤ le))) (PE.sym (⊓-suc-> (NP.≰⇒> (λ h → nd (ideal-contains-monomial nz1 n a m le h)))))
    where
    ⊓-suc-> : ∀ {v} → m < v → v ℕ.⊓ suc m PE.≡ suc (v ℕ.⊓ m)
    ⊓-suc-> {v} h = PE.trans (NP.m≥n⇒m⊓n≡n h) (PE.sym (PE.cong suc (NP.m≥n⇒m⊓n≡n (NP.<⇒≤ h))))

  -- the count over all n monomials is the valuation
  outside-total : outside n NP.≤-refl PE.≡ val n a
  outside-total = PE.trans (outside≡ n NP.≤-refl) (NP.m≤n⇒m⊓n≡m (val≤ n a))

------------------------------------------------------------------------
-- Spanning: every series is a multiple of a plus a remainder supported below val a.
-- Together with `outside-total` this says R/(a) is spanned by the val a monomials X⁰,…,X^(val a − 1).

Span : ℕ → Poly → Poly → Set _
Span n a p = ∃ λ x → ∃ λ r → (p ≈[ n ] ((a *ₚ x) +ₚ r)) × (∀ i → val n a ℕ.≤ i → coeff r i ≈ 0#)

-- a = X·a′ gives a·x = 0 ∷ (a′·x)
head-shift : ∀ a x → hd a ≈ 0# → (a *ₚ x) ≈ₚ (0# ∷ (tl a *ₚ x))
head-shift a x za = B.≈-trans (B.*-congˡ x (cons0 a za)) (B.≈-trans (B.*-assoc X (tl a) x) (B.≈-sym (shiftX (tl a *ₚ x))))

span : ∀ n a p → Span n a p
span zero a p = [] , [] , agree (λ i ()) , λ i _ → refl
span (suc n) a p with zero? (hd a)
... | no nz = x , [] , trans′ (proj₂ d) (lift (B.≈-sym (B.+-identityʳₚ (a *ₚ x)))) , λ i _ → refl
  where d = unit-case n a p nz
        x = proj₁ d
... | yes za with span n (tl a) (tl p)
...   | x , r′ , eq , van = x , (hd p ∷ r′) , agree go , vanish
  where
  ax = head-shift a x za
  go : ∀ i → i < suc n → coeff p i ≈ coeff ((a *ₚ x) +ₚ (hd p ∷ r′)) i
  go zero _ = sym (trans (coeff-+ (a *ₚ x) (hd p ∷ r′) 0) (trans (+ᴿ-cong (at ax 0) refl) (+-identityˡ (hd p))))
  go (suc j) (s≤s lt) = sym (trans (coeff-+ (a *ₚ x) (hd p ∷ r′) (suc j))
    (trans (+ᴿ-cong (at ax (suc j)) refl)
       (sym (trans (sym (coeff-tl p j)) (trans (low eq j lt) (coeff-+ (tl a *ₚ x) r′ j))))))
  vanish : ∀ i → suc (val n (tl a)) ℕ.≤ i → coeff (hd p ∷ r′) i ≈ 0#
  vanish zero ()
  vanish (suc j) le = van j (ℕ.s≤s⁻¹ le)

-- Coefficients below the valuation vanish.
below-val : ∀ n p i → i < val n p → coeff p i ≈ 0#
below-val zero p i ()
below-val (suc n) p i lt with zero? (hd p)
... | no _ = ⊥-elim (NP.n≮0 lt)
... | yes zp with i | lt
...   | zero | _ = zp
...   | suc j | s≤s lt′ = trans (sym (coeff-tl p j)) (below-val n (tl p) j lt′)

-- Independence: a remainder supported below val a that lies in (a) is zero modulo Xⁿ.
independent : ∀ n a r → (∀ i → val n a ℕ.≤ i → coeff r i ≈ 0#) → Div n a r → r ≈[ n ] []
independent n a r supp d = agree go
  where
  vle : val n a ℕ.≤ val n r
  vle = val-div⁻ n a r d
  go : ∀ i → i < n → coeff r i ≈ coeff [] i
  go i lt with i NP.<? val n a
  ... | yes below = below-val n r i (NP.<-≤-trans below vle)
  ... | no ¬below = supp i (NP.≮⇒≥ ¬below)
