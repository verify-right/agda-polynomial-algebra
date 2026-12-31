{-# OPTIONS --safe --without-K #-}
-- The monogenic extension F[X]/(f) of a discrete field F by an irreducible f.
--
-- f ∣ a is decidable (`divides?`). If f has degree d + 1, is irreducible
-- (`Irreducible f d`) and f ∤ a, Euclid's algorithm gives b with b·a ≡ 1 mod f
-- (`field-inverse`), so F[X]/(f) (`Congruence.quotient f`) is a field. Each
-- class has exactly one representative with deg f coefficients (`reduce`,
-- `unique-representative`): 1, X, …, X^d is a basis. An irreducible divisor of
-- a·b divides a or b (`euclid-lemma`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §1 and Chapter V, §1, Proposition 1.1.
-- Copied from agda-math `Algebra.Polynomial.FieldQuotient`.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `AdjoinRoot.instField` (Mathlib/RingTheory/AdjoinRoot.lean), which obtains
--   inverses classically; here Euclid's algorithm computes them.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.MonogenicField {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isField _≟_ as Deg
open import Algebra.Polynomial.Euclid isField _≟_ inverse
open import Algebra.Polynomial.Congruence isField
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (zeroˡ; zeroʳ) renaming (*-assoc to *-assocᴬ; *-identityʳ to *-1ʳ; *-identityˡ to *-1ˡ)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_; :-_; _:-_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
import Data.Empty
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

-- Fields have no zero divisors.
integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
integral {a} {b} a≢0 b≢0 ab≡0 = a≢0 a≡0
  where
  bi = proj₁ (inverse b b≢0)
  a≡0 : a ≡ 0#
  a≡0 = trans (sym (*-1ʳ a)) (trans (cong (a *_) (sym (proj₂ (inverse b b≢0))))
    (trans (sym (*-assocᴬ a b bi)) (trans (cong (_* bi) ab≡0) (zeroˡ bi))))

open Deg.Domain integral

-- Polynomials of degree 0 are constants.
constant : ∀ {g} → Degree g 0 → g ≈ₚ const (coeff g 0)
constant {g} D = coeffs λ { zero → refl ; (suc n) → above D (suc n) (s≤s z≤n) }

-- Scaling by c and then by c⁻¹.
unit-scale : ∀ {c} (c≢0 : c ≢ 0#) p → proj₁ (inverse c c≢0) · (c · p) ≈ₚ p
unit-scale {c} c≢0 p = ≈-trans (·-· ci c p) (coeffs λ n → trans (coeff-· (ci * c) p n)
  (trans (cong (_* coeff p n) (trans (CommutativeRing.*-comm Ring ci c) (proj₂ (inverse c c≢0)))) (*-1ˡ _)))
  where ci = proj₁ (inverse c c≢0)

const-* : ∀ c p → const c *ₚ p ≈ₚ c · p
const-* c p = ≈-trans (*-comm (const c) p) (*-const p c)

------------------------------------------------------------------------
-- Deciding divisibility.

divides? : ∀ f a {d} → Degree f d → Dec (f ∣ a)
divides? f a {d} D = decide (view r)
  where
  Dv = divide a f D
  q = Division.quotient Dv
  r = Division.remainder Dv
  e = Division.equation Dv
  decide : View r → Dec (f ∣ a)
  decide (zero-poly z) = yes (divides q (≈-trans e (≈-trans (+-cong ≈-refl z) (+-identityʳₚ (q *ₚ f)))))
  decide (degree k K lt) = no λ { (divides c ec) → impossible c ec }
    where
    impossible : ∀ c → a ≈ₚ c *ₚ f → Data.Empty.⊥
    impossible c ec with view (c +ₚ (-ₚ q))
    ... | zero-poly z = degree-nonzero K (≈-trans r≈ (zero-* f z))
      where
      r≈ : r ≈ₚ (c +ₚ (-ₚ q)) *ₚ f
      r≈ = begin
        r                         ≈⟨ P.solve 3 (λ q f r → r := (q :* f :+ r) :- q :* f) ≈-refl q f r ⟩
        (q *ₚ f +ₚ r) +ₚ (-ₚ (q *ₚ f)) ≈⟨ +-cong (≈-trans (≈-sym e) ec) ≈-refl ⟩
        c *ₚ f +ₚ (-ₚ (q *ₚ f))  ≈⟨ P.solve 3 (λ c q f → c :* f :- q :* f := (c :- q) :* f) ≈-refl c q f ⟩
        (c +ₚ (-ₚ q)) *ₚ f       ∎
    ... | degree j J _ = ℕP.<-irrefl refl (ℕP.<-≤-trans (subst (_< length r) k≡ lt)
            (subst (_≤ j ℕ.+ d) (sym (Division.short Dv)) (ℕP.m≤n+m d j)))
      where
      r≈ : r ≈ₚ (c +ₚ (-ₚ q)) *ₚ f
      r≈ = begin
        r                         ≈⟨ P.solve 3 (λ q f r → r := (q :* f :+ r) :- q :* f) ≈-refl q f r ⟩
        (q *ₚ f +ₚ r) +ₚ (-ₚ (q *ₚ f)) ≈⟨ +-cong (≈-trans (≈-sym e) ec) ≈-refl ⟩
        c *ₚ f +ₚ (-ₚ (q *ₚ f))  ≈⟨ P.solve 3 (λ c q f → c :* f :- q :* f := (c :- q) :* f) ≈-refl c q f ⟩
        (c +ₚ (-ₚ q)) *ₚ f       ∎
      k≡ : k ≡ j ℕ.+ d
      k≡ = degree-unique K (degree-cong (≈-sym r≈) (degree-* J D))

------------------------------------------------------------------------
-- Coprimality from the g.c.d.

coprime : ∀ {a b} (G : GCD a b) → Degree (GCD.g G) 0 → Coprime a b
coprime {a} {b} G D = bezout-data (ci · s) (ci · t) (begin
  const 1#                        ≈⟨ cons-cong (sym (trans (CommutativeRing.*-comm Ring ci c) cci)) ≈-refl ⟩
  ci · const c                    ≈⟨ ·-cong refl (≈-sym (constant D)) ⟩
  ci · g                          ≈⟨ ·-cong refl (GCD.bezout G) ⟩
  ci · (s *ₚ a +ₚ t *ₚ b)         ≈⟨ ·-+ ci (s *ₚ a) (t *ₚ b) ⟩
  ci · (s *ₚ a) +ₚ ci · (t *ₚ b)  ≈⟨ +-cong (≈-sym (·-* ci s a)) (≈-sym (·-* ci t b)) ⟩
  (ci · s) *ₚ a +ₚ (ci · t) *ₚ b  ∎)
  where
  g = GCD.g G
  s = GCD.s G
  t = GCD.t G
  c = coeff g 0
  ci = proj₁ (inverse c (leading D))
  cci = proj₂ (inverse c (leading D))

------------------------------------------------------------------------
-- Irreducible polynomials and inverses modulo them.

record Irreducible (f : Poly) (d : ℕ) : Set where
  field
    f-degree : Degree f (suc d)
    divisors : ∀ {g e} → g ∣ f → Degree g e → e ≡ 0 ⊎ e ≡ suc d

field-inverse : ∀ {f d a} → Irreducible f d → ¬ (f ∣ a) → Σ Poly λ b → b *ₚ a ≈[ f ] const 1#
field-inverse {f} {d} {a} I f∤a = decide (view g)
  where
  open Irreducible I
  G = gcd a f
  g = GCD.g G
  decide : View g → Σ Poly λ b → b *ₚ a ≈[ f ] const 1#
  decide (zero-poly z) = ⊥-elim (degree-nonzero f-degree
    (≈-trans (_∣_.equation (GCD.right G)) (≈-trans (*-congʳ u z) (*-zeroʳ u))))
    where u = _∣_.quotient (GCD.right G)
  decide (degree e E _) with divisors (GCD.right G) E
  ... | inj₁ refl = let C = coprime G E in Coprime.s C , inverse-mod C
  ... | inj₂ refl = ⊥-elim (f∤a associate)
    where
    u = _∣_.quotient (GCD.right G)
    eu : f ≈ₚ u *ₚ g
    eu = _∣_.equation (GCD.right G)
    v = _∣_.quotient (GCD.left G)
    ev : a ≈ₚ v *ₚ g
    ev = _∣_.equation (GCD.left G)
    associate : f ∣ a
    associate with view u
    ... | zero-poly zu = ⊥-elim (degree-nonzero f-degree (≈-trans eu (zero-* g zu)))
    ... | degree k K _ = divides (ci · v) (begin
        a                 ≈⟨ ev ⟩
        v *ₚ g            ≈⟨ *-congʳ v g≈ ⟩
        v *ₚ (ci · f)     ≈⟨ *-· v ci f ⟩
        ci · (v *ₚ f)     ≈⟨ ≈-sym (·-* ci v f) ⟩
        (ci · v) *ₚ f     ∎)
      where
      k≡0 : k ≡ 0
      k≡0 = ℕP.+-cancelʳ-≡ (suc d) k 0 (degree-unique (degree-cong (≈-sym eu) (degree-* K E)) f-degree)
      K₀ : Degree u 0
      K₀ = subst (Degree u) k≡0 K
      c = coeff u 0
      c≢0 = leading K₀
      ci = proj₁ (inverse c c≢0)
      g≈ : g ≈ₚ ci · f
      g≈ = ≈-sym (begin
        ci · f              ≈⟨ ·-cong refl (≈-trans eu (*-congˡ g (constant K₀))) ⟩
        ci · (const c *ₚ g) ≈⟨ ·-cong refl (const-* c g) ⟩
        ci · (c · g)        ≈⟨ unit-scale c≢0 g ⟩
        g                   ∎)

------------------------------------------------------------------------
-- Canonical representatives: F[X]/(f) has basis 1, X, …, X^(d−1).

-- Every class contains a polynomial with d coefficients …
reduce : ∀ {f d} → Degree f d → ∀ a → Σ Poly λ r → (length r ≡ d) × (a ≈[ f ] r)
reduce {f} {d} D a = r , Division.short Dv , mod (divides q (begin
    a +ₚ (-ₚ r)                   ≈⟨ +-cong (Division.equation Dv) ≈-refl ⟩
    (q *ₚ f +ₚ r) +ₚ (-ₚ r)       ≈⟨ P.solve 2 (λ x r → (x :+ r) :- r := x) ≈-refl (q *ₚ f) r ⟩
    q *ₚ f                        ∎))
  where
  Dv = divide a f D
  q = Division.quotient Dv
  r = Division.remainder Dv

-- … and only one: congruent polynomials with at most d coefficients are
-- equal.
unique-representative : ∀ {f d r s} → Degree f d → length r ℕ.≤ d → length s ℕ.≤ d →
  r ≈[ f ] s → r ≈ₚ s
unique-representative {f} {d} {r} {s} D lr ls (mod (divides c e)) with view (r +ₚ (-ₚ s))
... | zero-poly z = sub-zero r s z
... | degree j J lt with view c
...   | zero-poly zc = ⊥-elim (degree-nonzero J (≈-trans e (zero-* f zc)))
...   | degree i I _ = ⊥-elim (ℕP.<-irrefl refl (ℕP.<-≤-trans (subst (_< length (r +ₚ (-ₚ s))) j≡ lt)
          (ℕP.≤-trans (length-sub r s) (ℕP.≤-trans (ℕP.⊔-lub lr ls) (ℕP.m≤n+m d i)))))
  where
  j≡ : j ≡ i ℕ.+ d
  j≡ = degree-unique J (degree-cong (≈-sym e) (degree-* I D))
  length-sub : ∀ (r s : Poly) → length (r +ₚ (-ₚ s)) ℕ.≤ length r ℕ.⊔ length s
  length-sub [] s = ℕP.≤-reflexive (Data.List.Properties.length-map _ s)
    where import Data.List.Properties
  length-sub (a ∷ r) [] = ℕP.≤-refl
  length-sub (a ∷ r) (b ∷ s) = s≤s (length-sub r s)

------------------------------------------------------------------------
-- Euclid's lemma.

private
  inverse-coprime : ∀ {f a} → (Σ Poly λ s → s *ₚ a ≈[ f ] const 1#) → Coprime f a
  inverse-coprime {f} {a} (s , mod (divides c e)) = bezout-data (-ₚ c) s (≈-sym (begin
    (-ₚ c) *ₚ f +ₚ s *ₚ a                          ≈⟨ P.solve 5 (λ c f s a o → (:- c) :* f :+ s :* a := ((s :* a :- o) :- c :* f) :+ o) ≈-refl c f s a (const 1#) ⟩
    ((s *ₚ a +ₚ (-ₚ const 1#)) +ₚ (-ₚ (c *ₚ f))) +ₚ const 1#   ≈⟨ +-cong (+-cong e ≈-refl) ≈-refl ⟩
    ((c *ₚ f) +ₚ (-ₚ (c *ₚ f))) +ₚ const 1#        ≈⟨ +-cong (sub-self (c *ₚ f)) ≈-refl ⟩
    const 1#                                       ∎))

-- An irreducible f not dividing a is coprime to a.
irreducible-coprime : ∀ {f d a} → Irreducible f d → ¬ (f ∣ a) → Coprime f a
irreducible-coprime {f} {d} {a} I f∤a =
  inverse-coprime {f = f} {a = a} (field-inverse {f = f} {d = d} {a = a} I f∤a)

private
  coprime-divides-product : ∀ {f} a b → Coprime f a → f ∣ a *ₚ b → f ∣ b
  coprime-divides-product {f} a b (bezout-data s t e) (divides k ek) =
    divides (s *ₚ b +ₚ t *ₚ k) (begin
      b                                     ≈⟨ ≈-sym (*-identityˡ b) ⟩
      const 1# *ₚ b                         ≈⟨ *-congˡ b e ⟩
      (s *ₚ f +ₚ t *ₚ a) *ₚ b               ≈⟨ P.solve 5 (λ s f t a b → (s :* f :+ t :* a) :* b := s :* b :* f :+ t :* (a :* b)) ≈-refl s f t a b ⟩
      s *ₚ b *ₚ f +ₚ t *ₚ (a *ₚ b)          ≈⟨ +-cong ≈-refl (*-congʳ t ek) ⟩
      s *ₚ b *ₚ f +ₚ t *ₚ (k *ₚ f)          ≈⟨ P.solve 5 (λ s b t k f → s :* b :* f :+ t :* (k :* f) := (s :* b :+ t :* k) :* f) ≈-refl s b t k f ⟩
      (s *ₚ b +ₚ t *ₚ k) *ₚ f               ∎)

  euclid-case : ∀ {f d} a b → Irreducible f d → f ∣ a *ₚ b →
                Dec (f ∣ a) → (f ∣ a) ⊎ (f ∣ b)
  euclid-case a b I ab (yes f∣a) = inj₁ f∣a
  euclid-case {f} {d} a b I ab (no f∤a) =
    inj₂ (coprime-divides-product {f = f} a b
      (irreducible-coprime {f = f} {d = d} {a = a} I f∤a) ab)

-- f irreducible and f ∣ a·b give f ∣ a or f ∣ b.
euclid-lemma : ∀ {f d} a b → Irreducible f d → f ∣ a *ₚ b → (f ∣ a) ⊎ (f ∣ b)
euclid-lemma {f} {d} a b I ab =
  euclid-case {f = f} {d = d} a b I ab (divides? f a (Irreducible.f-degree I))
