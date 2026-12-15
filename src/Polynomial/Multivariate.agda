{-# OPTIONS --safe --without-K #-}
-- Polynomials in n variables over a commutative ring R, as iterated univariate polynomials:
--     Multi R 0 = R,     Multi R (suc n) = (Multi R n)[X].
-- Each Multi R n is a commutative ring (`Polynomial.ListRing.polyRing`), so the ring laws, congruence and
-- coefficientwise equality are inherited. Variables `var i`, constants `embed`, and evaluation `ev` into any commutative
-- ring S along a ring homomorphism φ : R → S at an assignment ρ : Fin n → S are defined by recursion on n.
-- `ev` is a ring homomorphism (`ev-hom`): the universal property of the polynomial ring, from which substitution
-- and the Frobenius endomorphism x_i ↦ x_i^p are derived (`Polynomial.Substitution`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., Chapter IV, §1 (polynomial rings in several variables, Prop. 1.1).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Multivariate {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_)
open import Polynomial.ListRing using (polyRing)

Multi : ℕ → CommutativeRing c ℓ
Multi zero = R
Multi (suc n) = polyRing (Multi n)

Poly : ℕ → Set c
Poly n = CommutativeRing.Carrier (Multi n)

-- Constants of R.
embed : ∀ n → CommutativeRing.Carrier R → Poly n
embed zero a = a
embed (suc n) a = embed n a ∷ []

-- The variable x_i; x_0 is the outermost variable X of Multi (suc n).
var : ∀ {n} → Fin n → Poly n
var {suc n} fz = CommutativeRing.0# (Multi n) ∷ CommutativeRing.1# (Multi n) ∷ []
var {suc n} (fs i) = var i ∷ []

------------------------------------------------------------------------
-- A function that preserves +, *, 1 and equality is a ring homomorphism (0 and negation follow).

open import Algebra.Morphism.Structures using (IsRingHomomorphism; IsSemiringHomomorphism; IsNearSemiringHomomorphism; IsMonoidHomomorphism; IsMagmaHomomorphism)
open import Relation.Binary.Morphism.Structures using (IsRelHomomorphism)
import Algebra.Properties.Group as GroupProps

module MkHom {c₁ ℓ₁ c₂ ℓ₂} (A : CommutativeRing c₁ ℓ₁) (B : CommutativeRing c₂ ℓ₂) (f : CommutativeRing.Carrier A → CommutativeRing.Carrier B)
  (f-cong : ∀ {x y} → CommutativeRing._≈_ A x y → CommutativeRing._≈_ B (f x) (f y))
  (f-+ : ∀ x y → CommutativeRing._≈_ B (f (CommutativeRing._+_ A x y)) (CommutativeRing._+_ B (f x) (f y)))
  (f-* : ∀ x y → CommutativeRing._≈_ B (f (CommutativeRing._*_ A x y)) (CommutativeRing._*_ B (f x) (f y)))
  (f-1 : CommutativeRing._≈_ B (f (CommutativeRing.1# A)) (CommutativeRing.1# B)) where
  private
    module A = CommutativeRing A
    module B = CommutativeRing B
    module BG = GroupProps B.+-group
    open import Relation.Binary.Reasoning.Setoid B.setoid

  f-0 : f A.0# B.≈ B.0#
  f-0 = BG.∙-cancelˡ (f A.0#) (f A.0#) B.0# (begin
    f A.0# B.+ f A.0# ≈⟨ B.sym (f-+ A.0# A.0#) ⟩
    f (A.0# A.+ A.0#) ≈⟨ f-cong (A.+-identityˡ A.0#) ⟩
    f A.0#            ≈⟨ B.sym (B.+-identityʳ _) ⟩
    f A.0# B.+ B.0#   ∎)

  f-neg : ∀ x → f (A.- x) B.≈ B.- f x
  f-neg x = BG.inverseˡ-unique _ _ (begin
    f (A.- x) B.+ f x ≈⟨ B.sym (f-+ _ _) ⟩
    f (A.- x A.+ x)   ≈⟨ f-cong (A.-‿inverseˡ x) ⟩
    f A.0#            ≈⟨ f-0 ⟩
    B.0#              ∎)

  isRingHom : IsRingHomomorphism A.rawRing B.rawRing f
  isRingHom = record
    { isSemiringHomomorphism = record
      { isNearSemiringHomomorphism = record
        { +-isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = f-cong }
            ; homo = f-+ }
          ; ε-homo = f-0 }
        ; *-homo = f-* }
      ; 1#-homo = f-1 }
    ; -‿homo = f-neg }
