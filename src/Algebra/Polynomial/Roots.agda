{-# OPTIONS --safe --without-K #-}
-- Roots with multiplicity: Σ mᵢ ≤ deg f.
--
-- Let A be an integral domain with decidable equality. If a₁, …, a_k are
-- distinct and (X − aᵢ)^mᵢ divides a nonzero f of degree d, then
-- m₁ + … + m_k ≤ d (`multiplicity-bound`). Divisibility is coefficient-
-- level (f ≈ₚ c·g), not equality of values: over 𝔽_q the value test
-- cannot see multiplicities, since X^q − X vanishes everywhere.
--
-- Steps:
--   * `factor`: synthetic division, f ≈ₚ q·(X − a) + f(a) (any ring);
--     hence f(a) = 0 ⇒ (X − a) ∣ f (`root-factor`).
--   * `strip`: if (X − a)^m ∣ h·f and h(a) ≠ 0 then (X − a)^m ∣ f
--     (cancel one factor X − a at a time).
--   * `product-divides`: for distinct aᵢ the product ∏(X − aᵢ)^mᵢ divides f.
--   * Degrees add (`Degree.Domain.degree-*`), so Σ mᵢ ≤ d.
-- `roots-bound` is the special case mᵢ = 1: a nonzero polynomial of degree
-- d has at most d distinct roots. `zero-of-roots`: a polynomial given by
-- n coefficients that vanishes at n distinct points is zero.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §1, Theorem 1.4 and Corollary 1.5 (number of roots).
-- Constructive counterpart of Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `Polynomial.card_roots'` (Mathlib/Algebra/Polynomial/Roots.lean;
--   Multiset.card p.roots ≤ natDegree p, roots counted with
--   `Polynomial.rootMultiplicity`), stated for explicit root lists with
--   multiplicity witnesses instead of the multiset of roots; and of
--   `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'` (same file),
--   with the list length of f in place of natDegree f + 1.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.Roots {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Degree isRing _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isRing _≟_ as Deg
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityʳ; zeroˡ; zeroʳ)
open import Polynomial.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

polySetoid : Setoid _ _
polySetoid = record { Carrier = Poly ; _≈_ = _≈ₚ_
  ; isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans } }

open import Relation.Binary.Reasoning.Setoid polySetoid

-- X − a.
lin : A → Poly
lin a = (- a) ∷ 1# ∷ []

pow : Poly → ℕ → Poly
pow p zero = const 1#
pow p (suc m) = p *ₚ pow p m

eval-lin : ∀ a b → eval (lin a) b ≡ b + (- a)
eval-lin a b = solve 2 (λ a b → :- a :+ b :* (con (+ 1) :+ b :* con (+ 0)) := b :+ (:- a)) refl a b

------------------------------------------------------------------------
-- The factor theorem (any commutative ring).

-- Quotient of synthetic division by X − a (Horner's scheme).
quot : A → Poly → Poly
quot a [] = []
quot a (c ∷ p) = eval p a ∷ quot a p

factor : ∀ a p → p ≈ₚ quot a p *ₚ lin a +ₚ const (eval p a)
factor a [] = split []
factor a (c ∷ p) = coeffs go
  where
  r = eval p a
  q = quot a p
  IH = factor a p
  L = lin a
  go : ∀ n → coeff (c ∷ p) n ≡ coeff ((r ∷ q) *ₚ L +ₚ const (c + a * r)) n
  go zero = sym (trans (coeff-+ ((r ∷ q) *ₚ L) (const (c + a * r)) zero)
    (trans (cong (λ v → v + (c + a * r)) (coeff-*-cons r q L zero))
    (solve 3 (λ a c r → (r :* (:- a) :+ con (+ 0)) :+ (c :+ a :* r) := c) refl a c r)))
  go (suc zero) = trans (at IH zero) (trans (coeff-+ (q *ₚ L) (const r) zero)
    (sym (trans (coeff-+ ((r ∷ q) *ₚ L) (const (c + a * r)) (suc zero))
    (trans (cong (λ v → v + 0#) (coeff-*-cons r q L (suc zero)))
    (solve 2 (λ r u → (r :* con (+ 1) :+ u) :+ con (+ 0) := u :+ r) refl r (coeff (q *ₚ L) zero))))))
  go (suc (suc k)) = trans (at IH (suc k)) (trans (coeff-+ (q *ₚ L) (const r) (suc k))
    (sym (trans (coeff-+ ((r ∷ q) *ₚ L) (const (c + a * r)) (suc (suc k)))
    (trans (cong (λ v → v + 0#) (coeff-*-cons r q L (suc (suc k))))
    (solve 2 (λ r u → (r :* con (+ 0) :+ u) :+ con (+ 0) := u :+ con (+ 0)) refl r (coeff (q *ₚ L) (suc k)))))))

root-factor : ∀ a p → eval p a ≡ 0# → lin a ∣ p
root-factor a p z = divides (quot a p) (≈-trans (factor a p)
  (≈-trans (+-cong {quot a p *ₚ lin a} {quot a p *ₚ lin a} {const (eval p a)} {[]} ≈-refl (coeffs λ { zero → z ; (suc n) → refl })) (+-identityʳₚ (quot a p *ₚ lin a))))

------------------------------------------------------------------------
-- Integral domains.

module Domain (1≢0 : 1# ≢ 0#) (integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#) where
  open Deg.Domain integral public

  lin-degree : ∀ a → Degree (lin a) 1
  lin-degree a = degree-at 1≢0 λ { (suc zero) (s≤s ()) ; (suc (suc n)) _ → refl }

  pow-degree : ∀ a m → Degree (pow (lin a) m) m
  pow-degree a zero = degree-at 1≢0 λ { (suc n) _ → refl }
  pow-degree a (suc m) = degree-* (lin-degree a) (pow-degree a m)

  lin-nonzero : ∀ {a b} → b ≢ a → eval (lin a) b ≢ 0#
  lin-nonzero {a} {b} b≢a z = b≢a (trans (solve 2 (λ a b → b := (b :+ (:- a)) :+ a) refl a b)
    (trans (cong (λ v → v + a) (trans (sym (eval-lin a b)) z)) (solve 1 (λ a → con (+ 0) :+ a := a) refl a)))

  pow-nonzero : ∀ {p x} m → eval p x ≢ 0# → eval (pow p m) x ≢ 0#
  pow-nonzero zero nz z = 1≢0 (trans (sym (eval-const 1# _)) z)
  pow-nonzero {p} {x} (suc m) nz z = integral nz (pow-nonzero m nz) (trans (sym (eval-* p (pow p m) x)) z)

  -- Values at a root of X − a vanish on multiples of X − a.
  private
    lin-root : ∀ a c → eval (c *ₚ lin a) a ≡ 0#
    lin-root a c = trans (eval-* c (lin a) a) (trans (cong (eval c a *_) (eval-lin a a))
      (solve 2 (λ a u → u :* (a :+ (:- a)) := con (+ 0)) refl a (eval c a)))

  -- Strip a cofactor that does not vanish at a.
  strip : ∀ a m h f → eval h a ≢ 0# → pow (lin a) m ∣ h *ₚ f → pow (lin a) m ∣ f
  strip a zero h f _ _ = divides f (≈-sym (*-identityʳ f))
  strip a (suc m) h f ha (divides c e) = divides c′ (begin
      f                     ≈⟨ f≈ ⟩
      f₁ *ₚ L               ≈⟨ *-congˡ L e′ ⟩
      (c′ *ₚ P) *ₚ L        ≈⟨ *-assoc c′ P L ⟩
      c′ *ₚ (P *ₚ L)        ≈⟨ *-congʳ c′ (*-comm P L) ⟩
      c′ *ₚ pow L (suc m)   ∎)
    where
    L = lin a
    P = pow L m
    f₁ = quot a f
    -- f(a) = 0, because h(a)·f(a) = c(a)·(a − a)·P(a) = 0.
    hf-root : eval (h *ₚ f) a ≡ 0#
    hf-root = trans (eval-cong a e) (trans (eval-cong a (≈-sym (*-assoc c L P)))
      (trans (eval-* (c *ₚ L) P a) (trans (cong (_* eval P a) (lin-root a c)) (zeroˡ _))))
    f-root : eval f a ≡ 0#
    f-root with eval f a ≟ 0#
    ... | yes z = z
    ... | no nz = ⊥-elim (integral ha nz (trans (sym (eval-* h f a)) hf-root))
    f≈ : f ≈ₚ f₁ *ₚ L
    f≈ = _∣_.equation (root-factor a f f-root)
    -- L·(h·f₁) ≈ L·(c·P); cancel L.
    cancelled : h *ₚ f₁ ≈ₚ c *ₚ P
    cancelled = cancel L (degree-nonzero (lin-degree a)) (begin
      L *ₚ (h *ₚ f₁)   ≈⟨ ≈-sym (*-assoc L h f₁) ⟩
      (L *ₚ h) *ₚ f₁   ≈⟨ *-congˡ f₁ (*-comm L h) ⟩
      (h *ₚ L) *ₚ f₁   ≈⟨ *-assoc h L f₁ ⟩
      h *ₚ (L *ₚ f₁)   ≈⟨ *-congʳ h (≈-trans (*-comm L f₁) (≈-sym f≈)) ⟩
      h *ₚ f           ≈⟨ e ⟩
      c *ₚ (L *ₚ P)    ≈⟨ ≈-sym (*-assoc c L P) ⟩
      (c *ₚ L) *ₚ P    ≈⟨ *-congˡ P (*-comm c L) ⟩
      (L *ₚ c) *ₚ P    ≈⟨ *-assoc L c P ⟩
      L *ₚ (c *ₚ P)    ∎)
    IH : P ∣ f₁
    IH = strip a m h f₁ ha (divides c cancelled)
    c′ = _∣_.quotient IH
    e′ : f₁ ≈ₚ c′ *ₚ P
    e′ = _∣_.equation IH

  ----------------------------------------------------------------------
  -- Products of distinct root factors.

  -- A list of roots with multiplicities.
  Roots : Set
  Roots = List (A × ℕ)

  factors : Roots → Poly
  factors [] = const 1#
  factors ((a , m) ∷ rs) = pow (lin a) m *ₚ factors rs

  total : Roots → ℕ
  total [] = 0
  total ((a , m) ∷ rs) = m ℕ.+ total rs

  Distinct : Roots → Set
  Distinct = AllPairs (λ r s → proj₁ r ≢ proj₁ s)

  Divide : Poly → Roots → Set
  Divide f = All (λ r → pow (lin (proj₁ r)) (proj₂ r) ∣ f)

  factors-degree : ∀ rs → Degree (factors rs) (total rs)
  factors-degree [] = degree-at 1≢0 λ { (suc n) _ → refl }
  factors-degree ((a , m) ∷ rs) = degree-* (pow-degree a m) (factors-degree rs)

  factors-nonzero : ∀ {b} rs → All (λ r → b ≢ proj₁ r) rs → eval (factors rs) b ≢ 0#
  factors-nonzero [] [] z = 1≢0 (trans (sym (eval-const 1# _)) z)
  factors-nonzero {b} ((a , m) ∷ rs) (b≢a ∷ rest) z =
    integral (pow-nonzero m (lin-nonzero b≢a)) (factors-nonzero rs rest)
      (trans (sym (eval-* (pow (lin a) m) (factors rs) b)) z)

  product-divides : ∀ f rs → Distinct rs → Divide f rs → factors rs ∣ f
  product-divides f [] [] [] = divides f (≈-sym (*-identityʳ f))
  product-divides f ((a , m) ∷ rs) (fresh ∷ distinct) (d ∷ ds) = divides c′ (begin
      f                       ≈⟨ e ⟩
      c *ₚ F                  ≈⟨ *-congˡ F e′ ⟩
      (c′ *ₚ P) *ₚ F          ≈⟨ *-assoc c′ P F ⟩
      c′ *ₚ (P *ₚ F)          ∎)
    where
    P = pow (lin a) m
    F = factors rs
    IH = product-divides f rs distinct ds
    c = _∣_.quotient IH
    e = _∣_.equation IH
    -- P ∣ f ≈ F·c, and F(a) ≠ 0.
    P∣Fc : P ∣ F *ₚ c
    P∣Fc = divides (_∣_.quotient d) (≈-trans (≈-sym (≈-trans e (*-comm c F))) (_∣_.equation d))
    P∣c : P ∣ c
    P∣c = strip a m F c (factors-nonzero rs fresh) P∣Fc
    c′ = _∣_.quotient P∣c
    e′ = _∣_.equation P∣c

  -- Σ mᵢ ≤ deg f for distinct roots aᵢ of multiplicity at least mᵢ.
  multiplicity-bound : ∀ {f d} rs → Degree f d → Distinct rs → Divide f rs → total rs ≤ d
  multiplicity-bound {f} {d} rs D distinct ds with product-divides f rs distinct ds
  ... | divides c e with view c
  ...   | zero-poly zc = ⊥-elim (degree-nonzero D (≈-trans e (zero-* (factors rs) zc)))
  ...   | degree k K _ = subst (total rs ≤_) (degree-unique (degree-cong (≈-sym e) (degree-* K (factors-degree rs))) D)
            (ℕP.m≤n+m (total rs) k)
    where open import Relation.Binary.PropositionalEquality using (subst)

  -- A nonzero polynomial of degree d has at most d distinct roots.
  roots-bound : ∀ {f d} (as : List A) → Degree f d → AllPairs _≢_ as → All (λ a → eval f a ≡ 0#) as → length as ≤ d
  roots-bound {f} {d} as D distinct zs =
    subst (_≤ d) (count as) (multiplicity-bound (map (_, 1) as) D (AllPairsP.map⁺ (AllPairs.map id distinct)) (AllP.map⁺ (All.map one zs)))
    where
    open import Relation.Binary.PropositionalEquality using (subst)
    open import Function.Base using (id)
    import Data.List.Relation.Unary.All as All
    import Data.List.Relation.Unary.AllPairs as AllPairs
    count : ∀ as → total (map (_, 1) as) ≡ length as
    count [] = refl
    count (a ∷ as) = cong suc (count as)
    one : ∀ {a} → eval f a ≡ 0# → pow (lin a) 1 ∣ f
    one {a} z = divides (_∣_.quotient r) (≈-trans (_∣_.equation r) (*-congʳ (_∣_.quotient r) (≈-sym (*-identityʳ (lin a)))))
      where r = root-factor a f z

  -- A polynomial with more distinct roots than coefficients is zero.
  zero-of-roots : ∀ f (as : List A) → length f ≤ length as → AllPairs _≢_ as →
    All (λ a → eval f a ≡ 0#) as → Zero f
  zero-of-roots f as le distinct zs with view f
  ... | zero-poly z = z
  ... | degree d D lt = ⊥-elim (ℕP.<-irrefl refl
    (ℕP.<-≤-trans lt (ℕP.≤-trans le (roots-bound as D distinct zs))))
