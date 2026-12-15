{-# OPTIONS --safe --without-K #-}
-- Frobenius lifts: for a prime p and F ∈ ℤ[x₀,…,x_{n−1}],  F(x₀^p,…,x_{n−1}^p) ≡ F^p  (mod p).
-- Proof. Both sides are ring homomorphisms ℤ[x] → ℤ[x]/(p) (the left by `subst-hom`, the right by `frob-hom`) that
-- send each variable x_i to x_i^p and agree on the integers, where x ↦ x^p is the identity: an integer is a multiple
-- of 1 and `Algebra.Frobenius.fermat` holds in characteristic p. `Polynomial.Multivariate.Eval.uniq` identifies both
-- with evaluation at (x_i^p).
-- Reference: M. Hazewinkel, "Witt vectors. Part 1", in Handbook of Algebra 6 (2009), §2 (the congruence F(x^p) ≡ F(x)^p).
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Primality using (Prime)
module Polynomial.WittFrobenius (n p : ℕ) (prime : Prime p) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Algebra.Morphism.Construct.Composition as Comp
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Relation.Binary.PropositionalEquality as _≡_
import Data.Integer.Properties as ℤP
import Polynomial.Multivariate as MV
open import Polynomial.MkHom

private module ℤR = CommutativeRing ℤP.+-*-commutativeRing
open MV ℤP.+-*-commutativeRing using (Multi; Poly; embed; var; embed-hom; subst; subst-hom; subst-var; subst-embed; module E)

private Q = Multi n
private module Q = CommutativeRing Q

open import Polynomial.FrobeniusHom Q prime using (P; M; frob; frob-hom; char)
private module M = CommutativeRing M
import Polynomial.ModIdeal Q P as I
import Algebra.Frobenius M as F
open F.Characteristic prime char using (fermat)
open import Algebra.Properties.Semiring.Mult M.semiring using (_×_)
open import Algebra.Properties.Semiring.Exp M.semiring using (_^_)

-- The structure map ℤ → Q/(p).
φ : ℤ → M.Carrier
φ = embed n

φ-hom : IsRingHomomorphism ℤR.rawRing M.rawRing φ
φ-hom = Comp.isRingHomomorphism M.trans (embed-hom n) I.proj-hom

module Ev = MV.Eval ℤP.+-*-commutativeRing M φ φ-hom
module Φ = IsRingHomomorphism φ-hom

-- A ring homomorphism out of ℤ sends k to k·1.
nat-image : ∀ k → φ (+ k) M.≈ (k × M.1#)
nat-image zero = Φ.0#-homo
nat-image (suc k) = M.trans (Φ.+-homo (+ 1) (+ k)) (M.+-cong Φ.1#-homo (nat-image k))

-- x ↦ x^p is a ring endomorphism of Q/(p).
open F.Characteristic prime char using (frobenius-+; frobenius-*; one^)
open import Algebra.Properties.Semiring.Exp M.semiring using (^-cong)
private
  ^-cong′ : ∀ {x y} → x M.≈ y → (x ^ p) M.≈ (y ^ p)
  ^-cong′ {x} {y} e = ^-cong {x} {y} {p} {p} e _≡_.refl
module FM = MkHom M M (λ x → x ^ p) ^-cong′ frobenius-+ frobenius-* (one^ p)

-- (φ a)^p = φ a for every integer a.
φ-fermat : ∀ a → (φ a ^ p) M.≈ φ a
φ-fermat (+ k) = M.trans (^-cong′ (nat-image k)) (M.trans (fermat k) (M.sym (nat-image k)))
φ-fermat -[1+ k ] = M.trans (^-cong′ (Φ.-‿homo (+ suc k)))
  (M.trans (FM.f-neg (φ (+ suc k))) (M.trans (M.-‿cong (φ-fermat (+ suc k))) (M.sym (Φ.-‿homo (+ suc k)))))

-- Powers in Q/(p) and in Q agree.
open import Algebra.Properties.Semiring.Exp Q.semiring using () renaming (_^_ to _^ᴼ_)

pow-agree : ∀ x k → (x ^ k) M.≈ (x ^ᴼ k)
pow-agree x zero = M.refl
pow-agree x (suc k) = M.*-cong M.refl (pow-agree x k)

-- The Frobenius substitution x_i ↦ x_i^p.
ρQ : Fin n → Q.Carrier
ρQ i = var i ^ᴼ p

ρ : Fin n → M.Carrier
ρ i = var i ^ p

-- F(x₀^p,…,x_{n−1}^p) ≡ F^p (mod p).
frobenius-lift : ∀ (F : Q.Carrier) → subst n n F ρQ M.≈ frob F
frobenius-lift F = M.trans (Ev.uniq n ρ (λ G → subst n n G ρQ) h2 hc2 hv2 F) (M.sym (Ev.uniq n ρ frob frob-hom φ-fermat (λ i → M.refl) F))
  where
  h2 : IsRingHomomorphism Q.rawRing M.rawRing (λ G → subst n n G ρQ)
  h2 = Comp.isRingHomomorphism M.trans (subst-hom n n ρQ) I.proj-hom
  hc2 : ∀ a → subst n n (embed n a) ρQ M.≈ φ a
  hc2 a = I.lift (subst-embed n n ρQ a)
  hv2 : ∀ i → subst n n (var i) ρQ M.≈ ρ i
  hv2 i = M.trans (I.lift (subst-var n n ρQ i)) (M.sym (pow-agree (var i) p))
