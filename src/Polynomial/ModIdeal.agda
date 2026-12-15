{-# OPTIONS --safe --without-K #-}
-- The quotient ring Q/(p) of a commutative ring Q by the principal ideal (p), without a quotient type:
-- same carrier, with a ≈ᵖ b iff a = b + p·c for some c. Every ring law of Q holds in Q/(p), and the identity
-- Q → Q/(p) is a ring homomorphism (`proj-hom`); p = 0 in Q/(p) (`p≈0`).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.ModIdeal {c ℓ} (Q : CommutativeRing c ℓ) (p : CommutativeRing.Carrier Q) where

open import Level using (_⊔_)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open CommutativeRing Q
open import Polynomial.IntegerSolver Q using (solve; _:=_; _:+_; _:*_; :-_; con)

infix 4 _≈ᵖ_
record _≈ᵖ_ (a b : Carrier) : Set (c ⊔ ℓ) where
  constructor cong-by
  field
    witness : Carrier
    equation : a ≈ b + p * witness
open _≈ᵖ_ public

lift : ∀ {a b} → a ≈ b → a ≈ᵖ b
lift {a} {b} e = cong-by 0# (trans e (sym (trans (+-cong refl (zeroʳ p)) (+-identityʳ b))))

refl′ : ∀ {a} → a ≈ᵖ a
refl′ = lift refl

sym′ : ∀ {a b} → a ≈ᵖ b → b ≈ᵖ a
sym′ {a} {b} (cong-by w e) = cong-by (- w) (sym (trans (+-cong e (refl {p * - w}))
  (solve 3 (λ b p w → (b :+ p :* w) :+ p :* (:- w) := b) refl b p w)))

trans′ : ∀ {a b d} → a ≈ᵖ b → b ≈ᵖ d → a ≈ᵖ d
trans′ {a} {b} {d} (cong-by w e) (cong-by v f) = cong-by (v + w)
  (trans (trans e (+-cong f refl)) (solve 4 (λ d p v w → (d :+ p :* v) :+ p :* w := d :+ p :* (v :+ w)) refl d p v w))

+-cong′ : ∀ {a a′ b b′} → a ≈ᵖ a′ → b ≈ᵖ b′ → (a + b) ≈ᵖ (a′ + b′)
+-cong′ {a} {a′} {b} {b′} (cong-by w e) (cong-by v f) = cong-by (w + v)
  (trans (+-cong e f) (solve 5 (λ a′ b′ p w v → (a′ :+ p :* w) :+ (b′ :+ p :* v) := (a′ :+ b′) :+ p :* (w :+ v)) refl a′ b′ p w v))

neg-cong′ : ∀ {a b} → a ≈ᵖ b → (- a) ≈ᵖ (- b)
neg-cong′ {a} {b} (cong-by w e) = cong-by (- w)
  (trans (-‿cong e) (solve 3 (λ b p w → :- (b :+ p :* w) := (:- b) :+ p :* (:- w)) refl b p w))

*-cong′ : ∀ {a a′ b b′} → a ≈ᵖ a′ → b ≈ᵖ b′ → (a * b) ≈ᵖ (a′ * b′)
*-cong′ {a} {a′} {b} {b′} (cong-by w e) (cong-by v f) = cong-by (w * b′ + a′ * v + p * w * v)
  (trans (*-cong e f) (solve 6 (λ a′ b′ p w v u → (a′ :+ p :* w) :* (b′ :+ p :* v) := a′ :* b′ :+ p :* (w :* b′ :+ a′ :* v :+ p :* w :* v)) refl a′ b′ p w v p))

-- Q/(p).
Mod : CommutativeRing c (c ⊔ ℓ)
Mod = record
  { Carrier = Carrier ; _≈_ = _≈ᵖ_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0# ; 1# = 1#
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record { refl = refl′ ; sym = sym′ ; trans = trans′ }
                ; ∙-cong = +-cong′ }
              ; assoc = λ x y z → lift (+-assoc x y z) }
            ; identity = (λ x → lift (+-identityˡ x)) , (λ x → lift (+-identityʳ x)) }
          ; inverse = (λ x → lift (-‿inverseˡ x)) , (λ x → lift (-‿inverseʳ x))
          ; ⁻¹-cong = neg-cong′ }
        ; comm = λ x y → lift (+-comm x y) }
      ; *-cong = *-cong′
      ; *-assoc = λ x y z → lift (*-assoc x y z)
      ; *-identity = (λ x → lift (*-identityˡ x)) , (λ x → lift (*-identityʳ x))
      ; distrib = (λ x y z → lift (distribˡ x y z)) , (λ x y z → lift (distribʳ x y z)) }
    ; *-comm = λ x y → lift (*-comm x y) } }
  where open import Data.Product.Base using (_,_)

-- The projection Q → Q/(p) is a ring homomorphism, and p = 0 in Q/(p).
proj-hom : IsRingHomomorphism rawRing (CommutativeRing.rawRing Mod) (λ x → x)
proj-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = lift } ; homo = λ x y → refl′ }
        ; ε-homo = refl′ }
      ; *-homo = λ x y → refl′ }
    ; 1#-homo = refl′ }
  ; -‿homo = λ x → refl′ }

p≈0 : p ≈ᵖ 0#
p≈0 = cong-by 1# (solve 1 (λ p → p := con (+ 0) :+ p :* con (+ 1)) refl p)
