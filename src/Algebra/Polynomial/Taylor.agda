{-# OPTIONS --safe --without-K #-}
-- Composition, Taylor expansion at a point and multiplicity by jets.
--
-- `compose p g` = p(g) by Horner's scheme; p ↦ p(g) is a ring
-- homomorphism (`compose-+`, `compose-*`), composition is associative
-- (`compose-assoc`) and X is its unit (`compose-X`).
-- The Taylor expansion of f at a is taylor a f = f(X + a); its k-th
-- coefficient is the k-th Hasse derivative of f at a (the jet of f at a).
-- Since (X + a)∘(X − a) = X, f = (taylor a f)(X − a) (`expand`), and
--   (X − a)^m ∣ f  ⟺  the first m Taylor coefficients of f at a vanish
-- (`jet⇒divides`, `divides⇒jet`), over any commutative ring. Over a
-- finite field this is the multiplicity test that evaluation alone
-- cannot provide.
-- Reference: H. Hasse, Theorie der höheren Differentiale in einem
--   algebraischen Funktionenkörper, J. reine angew. Math. 175 (1936);
--   S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1.
-- Related: agda-polynomial-algebra fe8875a `Polynomial.Hasse.taylor`,
--   `Polynomial.HasseRoot.root-factor` (dense representation, values).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.Taylor {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityʳ; +-identityˡ; zeroʳ; zeroˡ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
open import Data.List.Base using (List; []; _∷_; drop)
open import Data.Product.Base using (_,_) renaming (∃ to Σ′)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
import Polynomial.IntegerSolver Ring as S
open import Data.Integer.Base using (+_)

compose : Poly → Poly → Poly
compose [] g = []
compose (c ∷ p) g = const c +ₚ g *ₚ compose p g

------------------------------------------------------------------------
-- Composition is a ring homomorphism in its first argument.

compose-zero : ∀ {p} g → p ≈ₚ [] → compose p g ≈ₚ []
compose-zero {[]} g z = ≈-refl
compose-zero {c ∷ p} g z = begin
  const c +ₚ g *ₚ compose p g    ≈⟨ +-cong (cons-cong (at z zero) ≈-refl) (*-congʳ g (compose-zero {p} g (coeffs λ n → at z (suc n)))) ⟩
  const 0# +ₚ g *ₚ []            ≈⟨ +-cong (≈-sym (split [])) (*-zeroʳ g) ⟩
  []                             ∎

compose-cong : ∀ {p q} g → p ≈ₚ q → compose p g ≈ₚ compose q g
compose-cong {[]} {q} g e = ≈-sym (compose-zero g (≈-sym e))
compose-cong {a ∷ p} {[]} g e = compose-zero g e
compose-cong {a ∷ p} {b ∷ q} g e = +-cong (cons-cong (≈-head e) ≈-refl) (*-congʳ g (compose-cong g (≈-tail e)))

compose-+ : ∀ p q g → compose (p +ₚ q) g ≈ₚ compose p g +ₚ compose q g
compose-+ [] q g = ≈-refl
compose-+ (a ∷ p) [] g = ≈-sym (+-identityʳₚ _)
compose-+ (a ∷ p) (b ∷ q) g = begin
  const (a + b) +ₚ g *ₚ compose (p +ₚ q) g
    ≈⟨ +-cong (cons-cong refl ≈-refl) (*-congʳ g (compose-+ p q g)) ⟩
  (const a +ₚ const b) +ₚ g *ₚ (compose p g +ₚ compose q g)
    ≈⟨ P.solve 5 (λ a b g u v → (a :+ b) :+ g :* (u :+ v) := (a :+ g :* u) :+ (b :+ g :* v)) ≈-refl (const a) (const b) g (compose p g) (compose q g) ⟩
  (const a +ₚ g *ₚ compose p g) +ₚ (const b +ₚ g *ₚ compose q g) ∎

compose-const : ∀ c g → compose (const c) g ≈ₚ const c
compose-const c g = ≈-trans (+-cong ≈-refl (*-zeroʳ g)) (+-identityʳₚ (const c))

compose-· : ∀ c p g → compose (c · p) g ≈ₚ c · compose p g
compose-· c [] g = ≈-refl
compose-· c (a ∷ p) g = begin
  const (c * a) +ₚ g *ₚ compose (c · p) g     ≈⟨ +-cong ≈-refl (*-congʳ g (compose-· c p g)) ⟩
  const (c * a) +ₚ g *ₚ (c · compose p g)     ≈⟨ +-cong ≈-refl (*-· g c (compose p g)) ⟩
  const (c * a) +ₚ c · (g *ₚ compose p g)     ≈⟨ ≈-sym (·-+ c (const a) (g *ₚ compose p g)) ⟩
  c · (const a +ₚ g *ₚ compose p g)           ∎

compose-* : ∀ p q g → compose (p *ₚ q) g ≈ₚ compose p g *ₚ compose q g
compose-* [] q g = ≈-refl
compose-* (a ∷ p) q g = begin
  compose (a · q +ₚ (0# ∷ p *ₚ q)) g
    ≈⟨ compose-+ (a · q) (0# ∷ p *ₚ q) g ⟩
  compose (a · q) g +ₚ (const 0# +ₚ g *ₚ compose (p *ₚ q) g)
    ≈⟨ +-cong (compose-· a q g) (+-cong (≈-sym (split [])) (*-congʳ g (compose-* p q g))) ⟩
  a · compose q g +ₚ ([] +ₚ g *ₚ (compose p g *ₚ compose q g))
    ≈⟨ +-cong (≈-sym (≈-trans (*-comm (const a) (compose q g)) (*-const (compose q g) a))) ≈-refl ⟩
  const a *ₚ compose q g +ₚ g *ₚ (compose p g *ₚ compose q g)
    ≈⟨ P.solve 4 (λ a g u v → a :* v :+ g :* (u :* v) := (a :+ g :* u) :* v) ≈-refl (const a) g (compose p g) (compose q g) ⟩
  (const a +ₚ g *ₚ compose p g) *ₚ compose q g ∎

compose-X : ∀ p → compose p X ≈ₚ p
compose-X [] = ≈-refl
compose-X (a ∷ p) = begin
  const a +ₚ X *ₚ compose p X     ≈⟨ +-cong (≈-refl {const a}) (*-congʳ X (compose-X p)) ⟩
  const a +ₚ X *ₚ p               ≈⟨ +-cong (≈-refl {const a}) X-shift ⟩
  const a +ₚ (0# ∷ p)             ≈⟨ cons-cong (+-identityʳ a) ≈-refl ⟩
  a ∷ p                           ∎
  where
  X-shift : X *ₚ p ≈ₚ (0# ∷ p)
  X-shift = ≈-trans (*-comm X p) (≈-trans (*-shift p (1# ∷ [])) (cons-cong refl (*-identityʳ p)))

compose-assoc : ∀ p g h → compose (compose p g) h ≈ₚ compose p (compose g h)
compose-assoc [] g h = ≈-refl
compose-assoc (a ∷ p) g h = begin
  compose (const a +ₚ g *ₚ compose p g) h
    ≈⟨ compose-+ (const a) (g *ₚ compose p g) h ⟩
  compose (const a) h +ₚ compose (g *ₚ compose p g) h
    ≈⟨ +-cong (compose-const a h) (compose-* g (compose p g) h) ⟩
  const a +ₚ compose g h *ₚ compose (compose p g) h
    ≈⟨ +-cong ≈-refl (*-congʳ (compose g h) (compose-assoc p g h)) ⟩
  const a +ₚ compose g h *ₚ compose p (compose g h) ∎

------------------------------------------------------------------------
-- Taylor expansion.

-- X + a and X − a.
plus minus : A → Poly
plus a = a ∷ 1# ∷ []
minus a = (- a) ∷ 1# ∷ []

taylor : A → Poly → Poly
taylor a f = compose f (plus a)

private
  inverse-shift : ∀ a → compose (plus a) (minus a) ≈ₚ X
  inverse-shift a = coeffs go
    where
    go : ∀ n → coeff (compose (plus a) (minus a)) n ≡ coeff X n
    go zero = trans (coeff-+ (const a) (minus a *ₚ compose (1# ∷ []) (minus a)) zero) (trans (cong (λ v → a + v) (at m zero))
      (S.solve 1 (λ a → a S.:+ (S.:- a) S.:= S.con (+ 0)) refl a))
      where m = ≈-trans (*-congʳ (minus a) (compose-const 1# (minus a))) (*-identityʳ (minus a))
    go (suc n) = trans (coeff-+ (const a) (minus a *ₚ compose (1# ∷ []) (minus a)) (suc n))
      (trans (cong (λ v → 0# + v) (at m (suc n))) (trans (+-identityˡ _) (tail n)))
      where
      m = ≈-trans (*-congʳ (minus a) (compose-const 1# (minus a))) (*-identityʳ (minus a))
      tail : ∀ n → coeff (minus a) (suc n) ≡ coeff X (suc n)
      tail zero = refl
      tail (suc n) = refl

-- f = (taylor a f)(X − a).
expand : ∀ a f → f ≈ₚ compose (taylor a f) (minus a)
expand a f = ≈-sym (begin
  compose (compose f (plus a)) (minus a)   ≈⟨ compose-assoc f (plus a) (minus a) ⟩
  compose f (compose (plus a) (minus a))   ≈⟨ ≈-trans (compose-cong′ f (inverse-shift a)) (compose-X f) ⟩
  f                                        ∎)
  where
  -- Composition respects ≈ₚ in the second argument.
  compose-cong′ : ∀ p {g h} → g ≈ₚ h → compose p g ≈ₚ compose p h
  compose-cong′ [] e = ≈-refl
  compose-cong′ (c ∷ p) e = +-cong ≈-refl (*-cong e (compose-cong′ p e))

------------------------------------------------------------------------
-- Multiplicity by jets.

pow : Poly → ℕ → Poly
pow p zero = const 1#
pow p (suc m) = p *ₚ pow p m

private
  X-shift : ∀ p → X *ₚ p ≈ₚ (0# ∷ p)
  X-shift p = ≈-trans (*-comm X p) (≈-trans (*-shift p (1# ∷ [])) (cons-cong refl (*-identityʳ p)))

  compose-X′ : ∀ g → compose X g ≈ₚ g
  compose-X′ g = begin
    const 0# +ₚ g *ₚ (const 1# +ₚ g *ₚ [])   ≈⟨ +-cong (≈-sym (split [])) (*-congʳ g (≈-trans (+-cong (≈-refl {const 1#}) (*-zeroʳ g)) (+-identityʳₚ (const 1#)))) ⟩
    [] +ₚ g *ₚ const 1#                       ≈⟨ *-identityʳ g ⟩
    g                                         ∎

  compose-pow : ∀ m g → compose (pow X m) g ≈ₚ pow g m
  compose-pow zero g = compose-const 1# g
  compose-pow (suc m) g = ≈-trans (compose-* X (pow X m) g) (*-cong (compose-X′ g) (compose-pow m g))

  -- A polynomial whose first m coefficients vanish is Xᵐ·s.
  low-zero : ∀ m t → (∀ k → k < m → coeff t k ≡ 0#) → Σ′ λ s → t ≈ₚ pow X m *ₚ s
  low-zero zero t _ = t , ≈-sym (*-identityˡ t)
  low-zero (suc m) t z with low-zero m (tl t) (λ k k<m → trans (coeff-tl t k) (z (suc k) (s≤s k<m)))
  ... | s , e = s , (begin
    t                          ≈⟨ split t ⟩
    hd t ∷ tl t                ≈⟨ cons-cong (z 0 (s≤s z≤n)) e ⟩
    0# ∷ pow X m *ₚ s          ≈⟨ ≈-sym (X-shift (pow X m *ₚ s)) ⟩
    X *ₚ (pow X m *ₚ s)        ≈⟨ ≈-sym (*-assoc X (pow X m) s) ⟩
    pow X (suc m) *ₚ s         ∎)

  -- The first m coefficients of Xᵐ·u vanish.
  high : ∀ m u k → k < m → coeff (pow X m *ₚ u) k ≡ 0#
  high (suc m) u zero _ = at (≈-trans (*-assoc X (pow X m) u) (X-shift (pow X m *ₚ u))) zero
  high (suc m) u (suc k) (s≤s k<m) = trans (at (≈-trans (*-assoc X (pow X m) u) (X-shift (pow X m *ₚ u))) (suc k)) (high m u k k<m)

  shift-inverse : ∀ a → compose (minus a) (plus a) ≈ₚ X
  shift-inverse a = coeffs go
    where
    m = ≈-trans (*-congʳ (plus a) (compose-const 1# (plus a))) (*-identityʳ (plus a))
    go : ∀ n → coeff (compose (minus a) (plus a)) n ≡ coeff X n
    go zero = trans (coeff-+ (const (- a)) (plus a *ₚ compose (1# ∷ []) (plus a)) zero) (trans (cong (λ v → (- a) + v) (at m zero))
      (S.solve 1 (λ a → (S.:- a) S.:+ a S.:= S.con (+ 0)) refl a))
    go (suc n) = trans (coeff-+ (const (- a)) (plus a *ₚ compose (1# ∷ []) (plus a)) (suc n))
      (trans (cong (λ v → 0# + v) (at m (suc n))) (trans (+-identityˡ _) (tail n)))
      where
      tail : ∀ n → coeff (plus a) (suc n) ≡ coeff X (suc n)
      tail zero = refl
      tail (suc n) = refl

  -- Composition respects ≈ₚ in the second argument.
  compose-congʳ : ∀ p {g h} → g ≈ₚ h → compose p g ≈ₚ compose p h
  compose-congʳ [] e = ≈-refl
  compose-congʳ (c ∷ p) e = +-cong ≈-refl (*-cong e (compose-congʳ p e))

-- Vanishing jet of order m gives multiplicity m.
jet⇒divides : ∀ a f m → (∀ k → k < m → coeff (taylor a f) k ≡ 0#) → pow (minus a) m ∣ f
jet⇒divides a f m z with low-zero m (taylor a f) z
... | s , e = divides (compose s (minus a)) (begin
  f                                               ≈⟨ expand a f ⟩
  compose (taylor a f) (minus a)                  ≈⟨ compose-cong (minus a) e ⟩
  compose (pow X m *ₚ s) (minus a)                ≈⟨ compose-* (pow X m) s (minus a) ⟩
  compose (pow X m) (minus a) *ₚ compose s (minus a) ≈⟨ *-congˡ (compose s (minus a)) (compose-pow m (minus a)) ⟩
  pow (minus a) m *ₚ compose s (minus a)          ≈⟨ *-comm (pow (minus a) m) (compose s (minus a)) ⟩
  compose s (minus a) *ₚ pow (minus a) m          ∎)

-- Multiplicity m gives a vanishing jet of order m.
divides⇒jet : ∀ a f m → pow (minus a) m ∣ f → ∀ k → k < m → coeff (taylor a f) k ≡ 0#
divides⇒jet a f m (divides c e) k k<m = trans (at t≈ k) (high m (compose c (plus a)) k k<m)
  where
  powers : ∀ m → compose (pow (minus a) m) (plus a) ≈ₚ pow X m
  powers zero = compose-const 1# (plus a)
  powers (suc m) = ≈-trans (compose-* (minus a) (pow (minus a) m) (plus a)) (*-cong (shift-inverse a) (powers m))
  t≈ : taylor a f ≈ₚ pow X m *ₚ compose c (plus a)
  t≈ = begin
    compose f (plus a)                                   ≈⟨ compose-cong (plus a) e ⟩
    compose (c *ₚ pow (minus a) m) (plus a)              ≈⟨ compose-* c (pow (minus a) m) (plus a) ⟩
    compose c (plus a) *ₚ compose (pow (minus a) m) (plus a) ≈⟨ *-congʳ (compose c (plus a)) (powers m) ⟩
    compose c (plus a) *ₚ pow X m                        ≈⟨ *-comm (compose c (plus a)) (pow X m) ⟩
    pow X m *ₚ compose c (plus a)                        ∎
