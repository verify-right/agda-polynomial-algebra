{-# OPTIONS --safe --without-K #-}
-- Congruences of polynomials, quotient rings A[X]/(f) and the Chinese
-- remainder theorem, over any commutative ring A.
--
-- a ≈[ f ] b means f ∣ a − b (coefficient-level divisibility).
--   * `quotient f`: A[X]/(f) as a commutative ring whose elements are
--     polynomials and whose equality is ≈[ f ].
--   * `Coprime a b`: Bézout data 1 ≈ₚ s·a + t·b. Then s is an inverse
--     of a modulo b (`inverse-mod`).
--   * `crt`: for coprime a, b every pair (u, v) of residues has a common
--     lift x ≈[ a ] u, x ≈[ b ] v; `crt-unique`: a ∣ z and b ∣ z imply
--     ab ∣ z, so the lift is unique modulo ab.
--   * `coprime-*`, `coprime-pow`: a coprime to b and c is coprime to bc;
--     coprimality passes to powers. `crt-many`: residues modulo a list of
--     moduli, each coprime to the product of the later ones, have a common
--     lift.
-- No inverses of coefficients are needed: Bézout coefficients are data.
-- Over a field they are computed by `Algebra.Polynomial.Euclid`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter II, §2, Corollary 2.2 (Chinese remainder theorem for
--   comaximal ideals).
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `IsCoprime` (Mathlib/RingTheory/Coprime/Basic.lean) and
--   `Ideal.quotientInfRingEquivPiQuotient`
--   (Mathlib/RingTheory/Ideal/Quotient/Operations.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.Congruence {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using ([])
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_; :-_; _:-_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

-- f divides a − b.
Diff : Poly → Poly → Poly → Set
Diff f a b = f ∣ a +ₚ (-ₚ b)

infix 4 _≈[_]_
record _≈[_]_ (a f b : Poly) : Set where
  constructor mod
  field difference : Diff f a b

private
  -- Shorthand for a − b.
  infixl 6 _−_
  _−_ : Poly → Poly → Poly
  a − b = a +ₚ (-ₚ b)

module _ {f : Poly} where

  d≈⇒≈[] : ∀ {a b} → a ≈ₚ b → Diff f a b
  d≈⇒≈[] {a} {b} e = divides [] (begin
    a − b     ≈⟨ +-cong e ≈-refl ⟩
    b − b     ≈⟨ sub-self b ⟩
    []        ≈⟨ ≈-sym (zero-* f ≈-refl) ⟩
    [] *ₚ f   ∎)

  dmod-refl : ∀ {a} → Diff f a a
  dmod-refl {a} = d≈⇒≈[] {a} {a} ≈-refl

  dmod-sym : ∀ {a b} → Diff f a b → Diff f b a
  dmod-sym {a} {b} (divides c e) = divides (-ₚ c) (begin
    b − a             ≈⟨ P.solve 2 (λ a b → b :- a := :- (a :- b)) ≈-refl a b ⟩
    -ₚ (a − b)        ≈⟨ neg-cong e ⟩
    -ₚ (c *ₚ f)       ≈⟨ P.solve 2 (λ c f → :- (c :* f) := (:- c) :* f) ≈-refl c f ⟩
    (-ₚ c) *ₚ f       ∎)

  dmod-trans : ∀ {a b c} → Diff f a b → Diff f b c → Diff f a c
  dmod-trans {a} {b} {c} (divides x e) (divides y e′) = divides (x +ₚ y) (begin
    a − c                  ≈⟨ P.solve 3 (λ a b c → a :- c := (a :- b) :+ (b :- c)) ≈-refl a b c ⟩
    (a − b) +ₚ (b − c)     ≈⟨ +-cong e e′ ⟩
    x *ₚ f +ₚ y *ₚ f       ≈⟨ ≈-sym (*-distribʳ x y f) ⟩
    (x +ₚ y) *ₚ f          ∎)

  dmod-+ : ∀ {a a′ b b′} → Diff f a b → Diff f a′ b′ → Diff f (a +ₚ a′) (b +ₚ b′)
  dmod-+ {a} {a′} {b} {b′} (divides x e) (divides y e′) = divides (x +ₚ y) (begin
    (a +ₚ a′) − (b +ₚ b′)  ≈⟨ P.solve 4 (λ a a′ b b′ → (a :+ a′) :- (b :+ b′) := (a :- b) :+ (a′ :- b′)) ≈-refl a a′ b b′ ⟩
    (a − b) +ₚ (a′ − b′)   ≈⟨ +-cong e e′ ⟩
    x *ₚ f +ₚ y *ₚ f       ≈⟨ ≈-sym (*-distribʳ x y f) ⟩
    (x +ₚ y) *ₚ f          ∎)

  dmod-neg : ∀ {a b} → Diff f a b → Diff f (-ₚ a) (-ₚ b)
  dmod-neg {a} {b} (divides x e) = divides (-ₚ x) (begin
    (-ₚ a) − (-ₚ b)   ≈⟨ P.solve 2 (λ a b → (:- a) :- (:- b) := :- (a :- b)) ≈-refl a b ⟩
    -ₚ (a − b)        ≈⟨ neg-cong e ⟩
    -ₚ (x *ₚ f)       ≈⟨ P.solve 2 (λ x f → :- (x :* f) := (:- x) :* f) ≈-refl x f ⟩
    (-ₚ x) *ₚ f       ∎)

  dmod-* : ∀ {a a′ b b′} → Diff f a b → Diff f a′ b′ → Diff f (a *ₚ a′) (b *ₚ b′)
  dmod-* {a} {a′} {b} {b′} (divides x e) (divides y e′) = divides (a *ₚ y +ₚ x *ₚ b′) (begin
    a *ₚ a′ − b *ₚ b′                 ≈⟨ P.solve 4 (λ a a′ b b′ → a :* a′ :- b :* b′ := a :* (a′ :- b′) :+ (a :- b) :* b′) ≈-refl a a′ b b′ ⟩
    a *ₚ (a′ − b′) +ₚ (a − b) *ₚ b′   ≈⟨ +-cong (*-congʳ a e′) (*-congˡ b′ e) ⟩
    a *ₚ (y *ₚ f) +ₚ (x *ₚ f) *ₚ b′   ≈⟨ P.solve 5 (λ a y x f b′ → a :* (y :* f) :+ (x :* f) :* b′ := (a :* y :+ x :* b′) :* f) ≈-refl a y x f b′ ⟩
    (a *ₚ y +ₚ x *ₚ b′) *ₚ f          ∎)

  -- A multiple of f is congruent to zero.
  dmultiple-zero : ∀ c → Diff f (c *ₚ f) []
  dmultiple-zero c = divides c (+-identityʳₚ (c *ₚ f))

  -- The same laws for the congruence relation.
  ≈⇒≈[] : ∀ {a b} → a ≈ₚ b → a ≈[ f ] b
  ≈⇒≈[] {a} {b} e = mod (d≈⇒≈[] {a} {b} e)

  mod-refl : ∀ {a} → a ≈[ f ] a
  mod-refl {a} = mod (dmod-refl {a})

  mod-sym : ∀ {a b} → a ≈[ f ] b → b ≈[ f ] a
  mod-sym {a} {b} (mod d) = mod (dmod-sym {a} {b} d)

  mod-trans : ∀ {a b c} → a ≈[ f ] b → b ≈[ f ] c → a ≈[ f ] c
  mod-trans {a} {b} {c} (mod d) (mod d′) = mod (dmod-trans {a} {b} {c} d d′)

  mod-+ : ∀ {a a′ b b′} → a ≈[ f ] b → a′ ≈[ f ] b′ → a +ₚ a′ ≈[ f ] b +ₚ b′
  mod-+ {a} {a′} {b} {b′} (mod d) (mod d′) = mod (dmod-+ {a} {a′} {b} {b′} d d′)

  mod-neg : ∀ {a b} → a ≈[ f ] b → -ₚ a ≈[ f ] -ₚ b
  mod-neg {a} {b} (mod d) = mod (dmod-neg {a} {b} d)

  mod-* : ∀ {a a′ b b′} → a ≈[ f ] b → a′ ≈[ f ] b′ → a *ₚ a′ ≈[ f ] b *ₚ b′
  mod-* {a} {a′} {b} {b′} (mod d) (mod d′) = mod (dmod-* {a} {a′} {b} {b′} d d′)

  multiple-zero : ∀ c → c *ₚ f ≈[ f ] []
  multiple-zero c = mod (dmultiple-zero c)

-- A[X]/(f).
quotient : Poly → CommutativeRing _ _
quotient f = record
  { Carrier = Poly ; _≈_ = _≈[ f ]_ ; _+_ = _+ₚ_ ; _*_ = _*ₚ_ ; -_ = -ₚ_ ; 0# = [] ; 1# = const 1#
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record { refl = mod-refl ; sym = mod-sym ; trans = mod-trans }
                ; ∙-cong = mod-+ }
              ; assoc = λ a b c → ≈⇒≈[] (+-assoc a b c) }
            ; identity = (λ a → mod-refl) , (λ a → ≈⇒≈[] (+-identityʳₚ a)) }
          ; inverse = (λ a → ≈⇒≈[] (-ₚ-inverseˡ a)) , (λ a → ≈⇒≈[] (-ₚ-inverseʳ a))
          ; ⁻¹-cong = mod-neg }
        ; comm = λ a b → ≈⇒≈[] (+-comm a b) }
      ; *-cong = mod-*
      ; *-assoc = λ a b c → ≈⇒≈[] (*-assoc a b c)
      ; *-identity = (λ a → ≈⇒≈[] (*-identityˡ a)) , (λ a → ≈⇒≈[] (*-identityʳ a))
      ; distrib = (λ a b c → ≈⇒≈[] (*-distribˡ a b c)) , (λ a b c → ≈⇒≈[] (*-distribʳ b c a)) }
    ; *-comm = λ a b → ≈⇒≈[] (*-comm a b) } }

------------------------------------------------------------------------
-- Coprimality.

record Coprime (a b : Poly) : Set where
  constructor bezout-data
  field
    s t : Poly
    bezout : const 1# ≈ₚ s *ₚ a +ₚ t *ₚ b

coprime-sym : ∀ {a b} → Coprime a b → Coprime b a
coprime-sym (bezout-data s t e) = bezout-data t s (≈-trans e (+-comm (s *ₚ _) (t *ₚ _)))

-- s·a ≡ 1 modulo b.
inverse-mod : ∀ {a b} (C : Coprime a b) → Coprime.s C *ₚ a ≈[ b ] const 1#
inverse-mod {a} {b} (bezout-data s t e) = mod (divides (-ₚ t) (begin
  s *ₚ a − const 1#                 ≈⟨ +-cong ≈-refl (neg-cong e) ⟩
  s *ₚ a − (s *ₚ a +ₚ t *ₚ b)       ≈⟨ P.solve 4 (λ s a t b → s :* a :- (s :* a :+ t :* b) := (:- t) :* b) ≈-refl s a t b ⟩
  (-ₚ t) *ₚ b                       ∎))

------------------------------------------------------------------------
-- Chinese remainder theorem.

-- The lift u·t·b + v·s·a.
crt : ∀ {a b} → Coprime a b → ∀ u v → Σ Poly λ x → x ≈[ a ] u × x ≈[ b ] v
crt {a} {b} (bezout-data s t e) u v = x , mod (divides (v *ₚ s +ₚ (-ₚ (u *ₚ s))) (begin
    x − u                                 ≈⟨ +-cong ≈-refl (neg-cong (≈-trans (≈-sym (*-identityʳ u)) (*-congʳ u e))) ⟩
    x − u *ₚ (s *ₚ a +ₚ t *ₚ b)           ≈⟨ P.solve 6 (λ u v s t a b → (u :* (t :* b) :+ v :* (s :* a)) :- u :* (s :* a :+ t :* b) := (v :* s :- u :* s) :* a) ≈-refl u v s t a b ⟩
    (v *ₚ s − u *ₚ s) *ₚ a                ∎))
  , mod (divides (u *ₚ t +ₚ (-ₚ (v *ₚ t))) (begin
    x − v                                 ≈⟨ +-cong ≈-refl (neg-cong (≈-trans (≈-sym (*-identityʳ v)) (*-congʳ v e))) ⟩
    x − v *ₚ (s *ₚ a +ₚ t *ₚ b)           ≈⟨ P.solve 6 (λ u v s t a b → (u :* (t :* b) :+ v :* (s :* a)) :- v :* (s :* a :+ t :* b) := (u :* t :- v :* t) :* b) ≈-refl u v s t a b ⟩
    (u *ₚ t − v *ₚ t) *ₚ b                ∎))
  where
  x = u *ₚ (t *ₚ b) +ₚ v *ₚ (s *ₚ a)

-- Uniqueness modulo ab.
crt-unique : ∀ {a b z} → Coprime a b → a ∣ z → b ∣ z → (a *ₚ b) ∣ z
crt-unique {a} {b} {z} (bezout-data s t e) (divides w ew) (divides y ey) = divides (s *ₚ y +ₚ t *ₚ w) (begin
  z                                       ≈⟨ ≈-sym (*-identityʳ z) ⟩
  z *ₚ const 1#                           ≈⟨ *-congʳ z e ⟩
  z *ₚ (s *ₚ a +ₚ t *ₚ b)                 ≈⟨ P.solve 5 (λ z s a t b → z :* (s :* a :+ t :* b) := s :* a :* z :+ t :* b :* z) ≈-refl z s a t b ⟩
  s *ₚ a *ₚ z +ₚ t *ₚ b *ₚ z              ≈⟨ +-cong (*-congʳ (s *ₚ a) ey) (*-congʳ (t *ₚ b) ew) ⟩
  s *ₚ a *ₚ (y *ₚ b) +ₚ t *ₚ b *ₚ (w *ₚ a) ≈⟨ P.solve 6 (λ s a y b t w → s :* a :* (y :* b) :+ t :* b :* (w :* a) := (s :* y :+ t :* w) :* (a :* b)) ≈-refl s a y b t w ⟩
  (s *ₚ y +ₚ t *ₚ w) *ₚ (a *ₚ b)          ∎)

------------------------------------------------------------------------
-- Products of coprime polynomials.

-- 1 = (s a + t b)(s′ a + t′ c) = (s s′ a + s t′ c + t s′ b)·a + (t t′)·(b c).
coprime-* : ∀ {a b c} → Coprime a b → Coprime a c → Coprime a (b *ₚ c)
coprime-* {a} {b} {c} (bezout-data s t e) (bezout-data s′ t′ e′) =
  bezout-data (s *ₚ s′ *ₚ a +ₚ s *ₚ t′ *ₚ c +ₚ t *ₚ s′ *ₚ b) (t *ₚ t′) (begin
    const 1#                                       ≈⟨ ≈-sym (*-identityʳ (const 1#)) ⟩
    const 1# *ₚ const 1#                           ≈⟨ *-cong e e′ ⟩
    (s *ₚ a +ₚ t *ₚ b) *ₚ (s′ *ₚ a +ₚ t′ *ₚ c)     ≈⟨ P.solve 7 (λ s t s′ t′ a b c →
        (s :* a :+ t :* b) :* (s′ :* a :+ t′ :* c)
          := (s :* s′ :* a :+ s :* t′ :* c :+ t :* s′ :* b) :* a :+ (t :* t′) :* (b :* c)) ≈-refl s t s′ t′ a b c ⟩
    (s *ₚ s′ *ₚ a +ₚ s *ₚ t′ *ₚ c +ₚ t *ₚ s′ *ₚ b) *ₚ a +ₚ (t *ₚ t′) *ₚ (b *ₚ c) ∎)

coprime-one : ∀ a → Coprime a (const 1#)
coprime-one a = bezout-data [] (const 1#) (≈-sym (≈-trans (+-cong (zero-* a ≈-refl) ≈-refl) (*-identityˡ (const 1#))))

-- aᵐ and bⁿ are coprime when a and b are.
power : Poly → ℕ → Poly
power p zero = const 1#
power p (suc m) = p *ₚ power p m

coprime-powʳ : ∀ {a b} n → Coprime a b → Coprime a (power b n)
coprime-powʳ {a} zero C = coprime-one a
coprime-powʳ (suc n) C = coprime-* C (coprime-powʳ n C)

coprime-pow : ∀ {a b} m n → Coprime a b → Coprime (power a m) (power b n)
coprime-pow m n C = coprime-sym (coprime-powʳ m (coprime-sym (coprime-powʳ n C)))

------------------------------------------------------------------------
-- Chinese remainder theorem for several moduli.

-- Moduli and target residues; each modulus is coprime to the product of
-- the later ones.
data Residues : Set where
  [] : Residues
  _∷_ : Poly × Poly → Residues → Residues

modulus : Residues → Poly
modulus [] = const 1#
modulus ((m , _) ∷ rs) = m *ₚ modulus rs

data Separated : Residues → Set where
  [] : Separated []
  _∷_ : ∀ {m u rs} → Coprime m (modulus rs) → Separated rs → Separated ((m , u) ∷ rs)

data Solves (x : Poly) : Residues → Set where
  [] : Solves x []
  _∷_ : ∀ {m u rs} → x ≈[ m ] u → Solves x rs → Solves x ((m , u) ∷ rs)

-- x ≡ y modulo the product transfers a solution.
private
  mod-divisor : ∀ {m n x y} → x ≈[ m *ₚ n ] y → x ≈[ n ] y
  mod-divisor {m} {n} {x} {y} (mod (divides c e)) = mod (divides (c *ₚ m) (≈-trans e (≈-sym (*-assoc c m n))))

  mod-divisorˡ : ∀ {m n x y} → x ≈[ m *ₚ n ] y → x ≈[ m ] y
  mod-divisorˡ {m} {n} {x} {y} (mod (divides c e)) = mod (divides (c *ₚ n)
    (≈-trans e (≈-trans (*-congʳ c (*-comm m n)) (≈-sym (*-assoc c n m)))))

  solves-transfer : ∀ {x y} rs → x ≈[ modulus rs ] y → Solves y rs → Solves x rs
  solves-transfer [] _ [] = []
  solves-transfer ((m , u) ∷ rs) e (h ∷ hs) = mod-trans (mod-divisorˡ {m} {modulus rs} e) h ∷ solves-transfer rs (mod-divisor {m} e) hs

crt-many : ∀ rs → Separated rs → Σ Poly λ x → Solves x rs
crt-many [] [] = [] , []
crt-many ((m , u) ∷ rs) (C ∷ S) =
  let y , hy = crt-many rs S
      x , xm , xn = crt C u y
  in x , xm ∷ solves-transfer rs xn hy
