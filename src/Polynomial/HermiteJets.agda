{-# OPTIONS --safe --without-K #-}
-- Jets of G^u·r at a simple root a of G (G = (X − a)·H), over any commutative ring.
--   * the Hasse derivatives of G^u·r at a of order < u vanish (`jet-below`);
--   * the one of order u equals H(a)^u·r(a) (`jet-at`);  H(a) = G′(a).
-- These are the two facts behind the block-triangular observation matrix of the mixed-radix basis
-- b_(u,v) = G^u X^v (`Polynomial.MonicBaseExpansion`), whose diagonal blocks are G′(a)^u a^v.
-- Reference: Camps Moreno et al., "Duals of multiplicity codes", Des. Codes Cryptogr. 94:81 (2026),
-- https://doi.org/10.1007/s10623-026-01812-2, Lemma 4.6 / Thm 4.9 (footprint basis); the mixed-radix argument is a
-- reconstruction, not the paper's proof.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.HermiteJets {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R
open CommutativeRing R using (Carrier; 0#; 1#; _+_; _*_; -_; _≈_) renaming (refl to rfl; trans to rtrans; sym to rsym; zeroˡ to rzeroˡ; +-identityʳ to r+-identityʳ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.List.Base using (List; []; _∷_)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

private
  pow-cong : ∀ {p q} m → p ≈ₚ q → pow p m ≈ₚ pow q m
  pow-cong zero e = ≈-refl
  pow-cong (suc m) e = *-cong e (pow-cong m e)

  pow-* : ∀ p q m → pow (p *ₚ q) m ≈ₚ pow p m *ₚ pow q m
  pow-* p q zero = ≈-sym (*-identityˡ (const 1#))
  pow-* p q (suc m) = begin
    (p *ₚ q) *ₚ pow (p *ₚ q) m          ≈⟨ *-cong (≈-refl {p *ₚ q}) (pow-* p q m) ⟩
    (p *ₚ q) *ₚ (pow p m *ₚ pow q m)    ≈⟨ P.solve 4 (λ p q a b → (p :* q) :* (a :* b) := (p :* a) :* (q :* b)) ≈-refl p q (pow p m) (pow q m) ⟩
    (p *ₚ pow p m) *ₚ (q *ₚ pow q m)    ∎

  compose-pow : ∀ p m g → compose (pow p m) g ≈ₚ pow (compose p g) m
  compose-pow p zero g = compose-const 1# g
  compose-pow p (suc m) g = ≈-trans (compose-* p (pow p m) g) (*-cong (≈-refl {compose p g}) (compose-pow p m g))

  coeff0-* : ∀ p q → coeff (p *ₚ q) 0 ≈ coeff p 0 * coeff q 0
  coeff0-* [] q = rsym (rzeroˡ _)
  coeff0-* (a ∷ p) q = rtrans (coeff-*-cons a p q 0) (r+-identityʳ _)

  -- Constant coefficient of the Taylor expansion is the value.
  coeff0-taylor : ∀ a p → coeff (taylor a p) 0 ≈ eval p a
  coeff0-taylor a [] = rfl
  coeff0-taylor a (x ∷ p) = rtrans (coeff-+ (const x) (plus a *ₚ taylor a p) 0)
    (CommutativeRing.+-cong R rfl (rtrans (coeff0-* (plus a) (taylor a p)) (CommutativeRing.*-cong R rfl (coeff0-taylor a p))))

  -- Coefficient u of Xᵘ·s is the constant coefficient of s.
  coeff-X-pow : ∀ u s → coeff (pow X u *ₚ s) u ≈ coeff s 0
  coeff-X-pow zero s = at (*-identityˡ s) 0
  coeff-X-pow (suc u) s = rtrans (at (≈-trans (*-assoc X (pow X u) s) (X-shift (pow X u *ₚ s))) (suc u)) (coeff-X-pow u s)

-- Constant coefficient of the Taylor expansion at a is the value at a.
coeff0-taylor′ : ∀ a p → coeff (taylor a p) 0 ≈ eval p a
coeff0-taylor′ = coeff0-taylor

module _ (a : Carrier) (G H : Poly) (split : G ≈ₚ minus a *ₚ H) where

  -- Gᵘ·r ∈ (X − a)ᵘ.
  jet-below : ∀ u r k → k < u → coeff (taylor a (pow G u *ₚ r)) k ≈ 0#
  jet-below u r k k<u = divides⇒jet a _ u (divides (pow H u *ₚ r) eq) k k<u
    where
    eq : pow G u *ₚ r ≈ₚ (pow H u *ₚ r) *ₚ pow (minus a) u
    eq = begin
      pow G u *ₚ r                           ≈⟨ *-cong (≈-trans (pow-cong u split) (pow-* (minus a) H u)) ≈-refl ⟩
      (pow (minus a) u *ₚ pow H u) *ₚ r      ≈⟨ P.solve 3 (λ m h r → (m :* h) :* r := (h :* r) :* m) ≈-refl (pow (minus a) u) (pow H u) r ⟩
      (pow H u *ₚ r) *ₚ pow (minus a) u      ∎

  -- The jet of order u is H(a)ᵘ·r(a).
  jet-at : ∀ u r → coeff (taylor a (pow G u *ₚ r)) u ≈ eval (pow H u) a * eval r a
  jet-at u r = rtrans (at tay u) (rtrans (coeff-X-pow u _) (rtrans (coeff0-* (pow (taylor a H) u) (taylor a r))
    (CommutativeRing.*-cong R (rtrans (rsym (at (compose-pow H u (plus a)) 0)) coeff0-taylor-pow) (coeff0-taylor a r))))
    where
    coeff0-taylor-pow : coeff (taylor a (pow H u)) 0 ≈ eval (pow H u) a
    coeff0-taylor-pow = coeff0-taylor a (pow H u)
    tay : taylor a (pow G u *ₚ r) ≈ₚ pow X u *ₚ (pow (taylor a H) u *ₚ taylor a r)
    tay = begin
      compose (pow G u *ₚ r) (plus a)
        ≈⟨ compose-* (pow G u) r (plus a) ⟩
      compose (pow G u) (plus a) *ₚ taylor a r
        ≈⟨ *-cong (≈-trans (compose-cong (plus a) (pow-cong u split)) (≈-trans (compose-pow (minus a *ₚ H) u (plus a)) (pow-cong u (≈-trans (compose-* (minus a) H (plus a)) (*-cong (taylor-minus a) ≈-refl))))) ≈-refl ⟩
      pow (X *ₚ taylor a H) u *ₚ taylor a r
        ≈⟨ *-cong (pow-* X (taylor a H) u) ≈-refl ⟩
      (pow X u *ₚ pow (taylor a H) u) *ₚ taylor a r
        ≈⟨ *-assoc (pow X u) (pow (taylor a H) u) (taylor a r) ⟩
      pow X u *ₚ (pow (taylor a H) u *ₚ taylor a r) ∎
