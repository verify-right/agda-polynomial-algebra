{-# OPTIONS --safe --without-K #-}
-- A function that preserves equality, +, * and 1 is a ring homomorphism: 0 and negation follow.
module Polynomial.MkHom where

open import Algebra.Bundles using (CommutativeRing)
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

