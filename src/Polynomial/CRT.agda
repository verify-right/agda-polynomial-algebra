{-# OPTIONS --safe --cubical-compatible #-}
-- Multiplication in R[X]/(X^n+1) through residues.
-- Each residue map is multiplicative (Factor). If each residue determines
-- the value of a coefficient row at one interpolation node, the product's
-- row is recovered by interpolating the products of residues (Decode).
-- Split is the scalar case: residues are values at m = n roots of X^n + 1.
open import Algebra.Bundles using (CommutativeRing; Ring)
open import Algebra.Morphism.Structures using (IsRingWithoutOneHomomorphism)
module Polynomial.CRT {c ℓ} (R : CommutativeRing c ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (normal : ∀ a → CommutativeRing._≈_ R (nf a) a) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
import Algebra.Morphism.Construct.Identity as Id
import Polynomial.Negacyclic
module P = Polynomial.Negacyclic R nf normal
import Polynomial.Projection
import Polynomial.Newton R as N

-- A residue map that agrees with evaluation at a root z of X^n + 1 after a
-- change of coefficients is multiplicative. The implementation may return
-- any setoid-equal normal form.
module Factor {c′ ℓ′} (S : CommutativeRing c′ ℓ′) (φ : Carrier → CommutativeRing.Carrier S)
  (hom : IsRingWithoutOneHomomorphism (Ring.rawRingWithoutOne ring)
    (Ring.rawRingWithoutOne (CommutativeRing.ring S)) φ) where
  module T = CommutativeRing S
  module E = Polynomial.Projection R S nf normal φ hom
  module TP = Polynomial.Negacyclic S (λ x → x) (λ x → T.refl)

  module At {n : ℕ} (z : T.Carrier) (root : z TP.^ n T.≈ T.- T.1#)
    (residue : P.Poly n → T.Carrier)
    (represents : ∀ p → residue p T.≈ E.project p z) where

    product : ∀ a b → residue (P.mul a b) T.≈ residue a T.* residue b
    product a b = T.trans (represents (P.mul a b)) (T.trans (E.project-product a b z root)
      (T.*-cong (T.sym (represents a)) (T.sym (represents b))))

-- One output row of the product from m multiplicative residues. read i
-- extracts a scalar from residue i (a coefficient projection, say) and
-- observe says it is the row's value at node i.
module Decode {n m : ℕ} (nodes : Vec Carrier m) (units : N.Units nodes)
  {c′ ℓ′} (S : Fin m → CommutativeRing c′ ℓ′)
  (residue : (i : Fin m) → P.Poly n → CommutativeRing.Carrier (S i))
  (product : ∀ i a b → CommutativeRing._≈_ (S i) (residue i (P.mul a b))
    (CommutativeRing._*_ (S i) (residue i a) (residue i b)))
  (row : P.Poly n → Vec Carrier m)
  (read : (i : Fin m) → CommutativeRing.Carrier (S i) → Carrier)
  (cong : ∀ i {a b} → CommutativeRing._≈_ (S i) a b → read i a ≈ read i b)
  (observe : ∀ i p → read i (residue i p) ≈ N.eval (row p) (lookup nodes i)) where

  slots : P.Poly n → P.Poly n → Fin m → Carrier
  slots a b i = read i (CommutativeRing._*_ (S i) (residue i a) (residue i b))

  multiply : P.Poly n → P.Poly n → Vec Carrier m
  multiply a b = N.interpolate nodes units (slots a b)

  correct : ∀ a b → multiply a b N.≈ᵖ row (P.mul a b)
  correct a b = N.recover nodes units (slots a b) (row (P.mul a b))
    (λ i → trans (sym (cong i (product i a b))) (observe i (P.mul a b)))

-- Scalar CRT: n nodes, each a root of X^n + 1, with invertible differences.
module ScalarFactor = Factor R (λ x → x)
  (Id.isRingWithoutOneHomomorphism (Ring.rawRingWithoutOne ring) refl)

represents : ∀ {n} (p : P.Poly n) z → N.eval p z ≈ ScalarFactor.E.project p z
represents [] z = refl
represents (a ∷ as) z = +-cong refl (*-cong refl (represents as z))

module Split {n} (nodes : Vec Carrier n) (units : N.Units nodes)
  (roots : ∀ i → lookup nodes i P.^ n ≈ - 1#) where

  values : P.Poly n → Fin n → Carrier
  values a i = N.eval a (lookup nodes i)

  module F (i : Fin n) = ScalarFactor.At (lookup nodes i) (roots i)
    (λ p → values p i) (λ p → represents p (lookup nodes i))

  module CRT = Decode nodes units (λ i → R) (λ i p → values p i)
    (λ i → F.product i) (λ p → p) (λ i a → a) (λ i h → h) (λ i p → refl)

  open CRT public using (multiply; correct)

  -- Evaluation at the nodes and interpolation are mutually inverse.
  reconstruct : ∀ p → N.interpolate nodes units (values p) N.≈ᵖ p
  reconstruct p = N.recover nodes units (values p) p (λ i → refl)

  realize : ∀ y i → values (N.interpolate nodes units y) i ≈ y i
  realize = N.at-nodes nodes units
