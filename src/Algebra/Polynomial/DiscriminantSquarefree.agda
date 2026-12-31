{-# OPTIONS --safe --without-K #-}
-- Coprimality with the derivative and repeated factors.
--
-- Over any commutative ring:
--   * `square-divides-derivative`: h² ∣ f gives h ∣ f′;
--   * `coprime⇒squarefree`: if f and f′ are coprime, h² ∣ f gives h ∣ 1.
-- Over a discrete field:
--   * `repeated-factor`: if p is irreducible, p′ ≠ 0 and p divides f and f′,
--     then p² ∣ f.
-- p′ ≠ 0 holds in characteristic 0 and over perfect fields; it is needed
-- (p = X^q − t over 𝔽_q(t) is irreducible and p′ = 0).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §1, Theorem 1.11 and Chapter V, §6.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `Polynomial.Separable.squarefree`
--   (Mathlib/FieldTheory/Separable.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.DiscriminantSquarefree {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Congruence isRing
open import Algebra.Polynomial.Derivative isRing
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

square-divides-derivative : ∀ {f h} → h *ₚ h ∣ f → h ∣ f ′
square-divides-derivative {f} {h} (divides q e) =
  divides (q ′ *ₚ h +ₚ (q *ₚ h ′ +ₚ q *ₚ h ′)) (begin
    f ′                                          ≈⟨ deriv-cong e ⟩
    (q *ₚ (h *ₚ h)) ′                            ≈⟨ deriv-* q (h *ₚ h) ⟩
    q ′ *ₚ (h *ₚ h) +ₚ q *ₚ (h *ₚ h) ′            ≈⟨ +-cong ≈-refl (*-congʳ q (deriv-* h h)) ⟩
    q ′ *ₚ (h *ₚ h) +ₚ q *ₚ (h ′ *ₚ h +ₚ h *ₚ h ′)
      ≈⟨ P.solve 4 (λ q q′ h h′ → q′ :* (h :* h) :+ q :* (h′ :* h :+ h :* h′) := (q′ :* h :+ (q :* h′ :+ q :* h′)) :* h) ≈-refl q (q ′) h (h ′) ⟩
    (q ′ *ₚ h +ₚ (q *ₚ h ′ +ₚ q *ₚ h ′)) *ₚ h     ∎)

private
  -- 1 = s·f + t·f′ with f = q·h² and f′ = r·h.
  unit-factor : ∀ s t q r h {f g} → const 1# ≈ₚ s *ₚ f +ₚ t *ₚ g → f ≈ₚ q *ₚ (h *ₚ h) → g ≈ₚ r *ₚ h → h ∣ const 1#
  unit-factor s t q r h e eq er = divides (s *ₚ (q *ₚ h) +ₚ t *ₚ r)
    (≈-trans e (≈-trans (+-cong (*-congʳ s eq) (*-congʳ t er))
      (P.solve 5 (λ s q h t r → s :* (q :* (h :* h)) :+ t :* (r :* h) := (s :* (q :* h) :+ t :* r) :* h) ≈-refl s q h t r)))

coprime⇒squarefree : ∀ {f h} → Coprime f (f ′) → h *ₚ h ∣ f → h ∣ const 1#
coprime⇒squarefree {f} {h} (bezout-data s t e) hh =
  unit-factor s t (_∣_.quotient hh) (_∣_.quotient d) h {f} {f ′} e (_∣_.equation hh) (_∣_.equation d)
  where
  d : h ∣ f ′
  d = square-divides-derivative {f} {h} hh

module Field
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

  open import Algebra.Polynomial.Degree isRing _≟_ hiding (module Domain)
  import Algebra.Polynomial.Degree isRing _≟_ as Deg
  open import Algebra.Polynomial.MonogenicField isRing _≟_ inverse
  open import Data.Nat.Base using (suc; _≤_; s≤s)
  import Data.Nat.Properties as ℕP
  open import Data.Sum.Base using (inj₁; inj₂)
  open import Data.Empty using (⊥-elim)
  open import Relation.Nullary using (¬_)
  open import Relation.Binary.PropositionalEquality using (refl; trans)

  -- An irreducible p with p′ ≠ 0 does not divide p′.
  not-divides-derivative : ∀ {p d} → Irreducible p d → ¬ Zero (p ′) → ¬ (p ∣ p ′)
  not-divides-derivative {p} {d} I nz (divides c e) with view c
  ... | zero-poly z = nz (≈-trans e (zero-* p z))
  ... | degree j J _ = leading top (vanish-p′ (j ℕ+ suc d) (ℕP.m≤n+m (suc d) j))
    where
    open import Data.Nat.Base using () renaming (_+_ to _ℕ+_)
    open import Algebra.Polynomial.DegreeBound isRing using (Below; below; vanish)
    open Deg.Domain integral using (degree-*)
    D = Irreducible.f-degree I
    top : Degree (p ′) (j ℕ+ suc d)
    top = degree-cong (≈-sym e) (degree-* J D)
    B : Below p (suc (suc d))
    B = below λ n le → above D n le
    vanish-p′ : ∀ n → suc d ≤ n → coeff (p ′) n ≡ 0#
    vanish-p′ = vanish (deriv-below B)

  repeated-factor : ∀ {p d f} → Irreducible p d → ¬ Zero (p ′) → p ∣ f → p ∣ f ′ → p *ₚ p ∣ f
  repeated-factor {p} {d} {f} I nz (divides q e) (divides r er) =
    case (euclid-lemma {f = p} {d = d} q (p ′) I product)
    where
    product : p ∣ q *ₚ p ′
    product = divides (r +ₚ (-ₚ q ′)) (begin
      q *ₚ p ′
        ≈⟨ P.solve 2 (λ x y → y := (x :+ y) :+ (P.:- x)) ≈-refl (q ′ *ₚ p) (q *ₚ p ′) ⟩
      (q ′ *ₚ p +ₚ q *ₚ p ′) +ₚ (-ₚ (q ′ *ₚ p))
        ≈⟨ +-cong (≈-trans (≈-sym (deriv-* q p)) (≈-trans (deriv-cong (≈-sym e)) er)) ≈-refl ⟩
      r *ₚ p +ₚ (-ₚ (q ′ *ₚ p))
        ≈⟨ P.solve 3 (λ r s p → r :* p :+ (P.:- (s :* p)) := (r :+ (P.:- s)) :* p) ≈-refl r (q ′) p ⟩
      (r +ₚ (-ₚ q ′)) *ₚ p ∎)
    case : _ → p *ₚ p ∣ f
    case (inj₁ (divides k ek)) = divides k (≈-trans e (≈-trans (*-congˡ p ek) (*-assoc k p p)))
    case (inj₂ bad) = ⊥-elim (not-divides-derivative I nz bad)
