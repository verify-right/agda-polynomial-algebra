{-# OPTIONS --safe --without-K #-}
-- For a commutative ring Q and a prime p, x ↦ x^p is a ring homomorphism Q → Q/(p·1).
-- It is the Frobenius endomorphism of Q/(p·1), which has characteristic p (`Algebra.Frobenius`), composed with the
-- projection Q → Q/(p·1) (`Polynomial.ModIdeal`).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
import Relation.Binary.PropositionalEquality as _≡_
open import Data.Nat.Primality using (Prime)
module Polynomial.FrobeniusHom {c ℓ} (Q : CommutativeRing c ℓ) {p : ℕ} (prime : Prime p) where

open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring Q) using (_×_)
import Algebra.Morphism.Construct.Composition as Comp
open import Polynomial.MkHom

private module Q = CommutativeRing Q

-- The ideal (p·1).
P : Q.Carrier
P = p × Q.1#

import Polynomial.ModIdeal Q P as I
M : CommutativeRing c (c ⊔ ℓ)
M = I.Mod
private module M = CommutativeRing M

-- Natural multiples agree in Q and Q/(p·1).
open import Algebra.Properties.Semiring.Mult M.semiring using () renaming (_×_ to _×ᴹ_)
open import Data.Nat.Base using (zero; suc)

mult-agree : ∀ n x → (n ×ᴹ x) M.≈ (n × x)
mult-agree zero x = M.refl
mult-agree (suc n) x = M.trans (M.+-cong M.refl (mult-agree n x)) M.refl

char : (p ×ᴹ M.1#) M.≈ M.0#
char = M.trans (mult-agree p Q.1#) I.p≈0

import Algebra.Frobenius M as F
open F.Characteristic prime char using (frobenius-+; frobenius-*; one^)
open import Algebra.Properties.Semiring.Exp M.semiring using (_^_; ^-cong)

-- x ↦ x^p : Q → Q/(p·1).
frob : Q.Carrier → M.Carrier
frob x = x ^ p

frob-hom : IsRingHomomorphism Q.rawRing M.rawRing frob
frob-hom = h.isRingHom
  where
  module h = MkHom Q M frob (λ {x} {y} e → ^-cong {x} {y} {p} {p} (I.lift e) _≡_.refl) frobenius-+ frobenius-* (one^ p)
