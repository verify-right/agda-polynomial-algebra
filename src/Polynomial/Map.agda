{-# OPTIONS --safe --without-K #-}
-- Coefficientwise image of list polynomials under a ring homomorphism f : R → S.
--   mapP f (p + q) = mapP f p + mapP f q,   mapP f (p · q) = mapP f p · mapP f q,   mapP f (const a) = const (f a).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Polynomial.Map {c₁ ℓ₁ c₂ ℓ₂} (R : CommutativeRing c₁ ℓ₁) (S : CommutativeRing c₂ ℓ₂)
  (f : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) f) where

import Polynomial.ListRing R as PR
import Polynomial.ListRing S as PS
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base using (ℕ; zero; suc)
module R = CommutativeRing R
module S = CommutativeRing S
open IsRingHomomorphism hom using (*-homo; +-homo; 1#-homo; 0#-homo; ⟦⟧-cong)

mapP : PR.Poly → PS.Poly
mapP = map f

map-coeff : ∀ p i → PS.coeff (mapP p) i S.≈ f (PR.coeff p i)
map-coeff [] i = S.sym 0#-homo
map-coeff (a ∷ p) zero = S.refl
map-coeff (a ∷ p) (suc i) = map-coeff p i

map-cong : ∀ {p q} → p PR.≈ₚ q → mapP p PS.≈ₚ mapP q
map-cong {p} {q} e = PS.coeffs λ i → S.trans (map-coeff p i) (S.trans (⟦⟧-cong (PR.at e i)) (S.sym (map-coeff q i)))

map-+ : ∀ p q → mapP (p PR.+ₚ q) PS.≈ₚ mapP p PS.+ₚ mapP q
map-+ [] q = PS.≈-refl
map-+ (a ∷ p) [] = PS.≈-refl
map-+ (a ∷ p) (b ∷ q) = PS.cons-cong (+-homo _ _) (map-+ p q)

map-· : ∀ a p → mapP (a PR.· p) PS.≈ₚ f a PS.· mapP p
map-· a [] = PS.≈-refl
map-· a (x ∷ p) = PS.cons-cong (*-homo _ _) (map-· a p)

map-* : ∀ p q → mapP (p PR.*ₚ q) PS.≈ₚ mapP p PS.*ₚ mapP q
map-* [] q = PS.≈-refl
map-* (a ∷ p) q = PS.≈-trans (map-+ (a PR.· q) (R.0# ∷ p PR.*ₚ q))
  (PS.≈-trans (PS.+-cong (map-· a q) (PS.cons-cong 0#-homo (map-* p q))) PS.≈-refl)

map-const : ∀ a → mapP (PR.const a) PS.≈ₚ PS.const (f a)
map-const a = PS.≈-refl
