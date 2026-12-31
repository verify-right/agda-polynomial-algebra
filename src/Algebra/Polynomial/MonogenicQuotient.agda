{-# OPTIONS --safe --without-K #-}
-- F[X]/(f) on canonical representatives, with propositional equality.
--
-- For f of degree d over a discrete field F, every class of F[X]/(f) has
-- exactly one representative with d coefficients (`MonogenicField.reduce`,
-- `unique-representative`). On these vectors Vec F d the operations
-- x ⊕ y = norm(x + y), x ⊗ y = norm(x·y), … form a commutative ring with
-- propositional equality (`isCommutativeRing`), with decidable equality
-- (`_≟ₖ_`); when f is irreducible every nonzero element has an inverse
-- (`inverseₖ`). So F[X]/(f) is again a discrete field in the sense of
-- `Algebra.Polynomial.Euclid`, and every polynomial module applies over it:
-- towers F ⊂ F[X]/(f) ⊂ (F[X]/(f))[Y]/(g) are iterated quotients.
-- The ring laws transfer from `Congruence.quotient f` because
-- norm u = norm v exactly when u ≡ v mod f (`norm-unique`) and
-- norm u ≡ u mod f (`norm-correct`).
-- Copied from agda-math `Algebra.Polynomial.CanonicalQuotient`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter V, §1 (F[X]/(p) as a field extension of degree deg p).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.MonogenicQuotient {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (f : List A) {d : ℕ}
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
open import Algebra.Polynomial.Congruence isField
open import Algebra.Polynomial.MonogenicField isField _≟_ inverse
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Nat.Properties as ℕP
open import Data.List.Base using ([]; _∷_; length)
open import Data.Vec.Base as Vec using (Vec; toList; fromList)
import Data.Vec.Properties as VecP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂; subst)

module _ (D : Degree f d) where

  Elem : Set
  Elem = Vec A d

  toP : Elem → Poly
  toP = toList

  private
    toList-subst : ∀ {m n} (e : m ≡ n) (v : Vec A m) → toList (subst (Vec A) e v) ≡ toList v
    toList-subst refl v = refl

    -- Vectors with coefficientwise equal lists are equal.
    vec-ext : ∀ {k} (u v : Vec A k) → toList u ≈ₚ toList v → u ≡ v
    vec-ext Vec.[] Vec.[] e = refl
    vec-ext (a Vec.∷ u) (b Vec.∷ v) e = cong₂ Vec._∷_ (≈-head e) (vec-ext u v (≈-tail e))

    length-toList : ∀ (v : Elem) → length (toP v) ℕ.≤ d
    length-toList v = ℕP.≤-reflexive (VecP.length-toList v)

  norm : Poly → Elem
  norm p = subst (Vec A) (proj₁ (proj₂ (reduce D p))) (fromList (proj₁ (reduce D p)))

  norm-correct : ∀ p → toP (norm p) ≈[ f ] p
  norm-correct p = mod-sym (P.subst (λ r → p ≈[ f ] r) (sym (trans (toList-subst _ _) (VecP.toList∘fromList _))) (proj₂ (proj₂ (reduce D p))))

  norm-unique : ∀ {p q} → p ≈[ f ] q → norm p ≡ norm q
  norm-unique {p} {q} e = vec-ext (norm p) (norm q)
    (unique-representative D (length-toList (norm p)) (length-toList (norm q))
      (mod-trans (norm-correct p) (mod-trans e (mod-sym (norm-correct q)))))

  norm-toP : ∀ v → norm (toP v) ≡ v
  norm-toP v = vec-ext (norm (toP v)) v
    (unique-representative D (length-toList (norm (toP v))) (length-toList v) (norm-correct (toP v)))

  -- The operations.
  infixl 6 _+ₖ_
  infixl 7 _*ₖ_
  _+ₖ_ _*ₖ_ : Elem → Elem → Elem
  x +ₖ y = norm (toP x +ₚ toP y)
  x *ₖ y = norm (toP x *ₚ toP y)

  -ₖ_ : Elem → Elem
  -ₖ x = norm (-ₚ toP x)

  0ₖ 1ₖ : Elem
  0ₖ = norm []
  1ₖ = norm (const 1#)

  private
    Q = quotient f
    module Q = CommutativeRing Q

    -- toP is a homomorphism up to congruence.
    t+ : ∀ x y → toP (x +ₖ y) ≈[ f ] toP x +ₚ toP y
    t+ x y = norm-correct _
    t* : ∀ x y → toP (x *ₖ y) ≈[ f ] toP x *ₚ toP y
    t* x y = norm-correct _
    t- : ∀ x → toP (-ₖ x) ≈[ f ] -ₚ toP x
    t- x = norm-correct _

    -- Two elements are equal when their representatives are congruent.
    ≡ₖ : ∀ {x y} → toP x ≈[ f ] toP y → x ≡ y
    ≡ₖ {x} {y} e = trans (sym (norm-toP x)) (trans (norm-unique e) (norm-toP y))

  private
    +-assocₖ : ∀ x y z → (x +ₖ y) +ₖ z ≡ x +ₖ (y +ₖ z)
    +-assocₖ x y z = ≡ₖ (Q.trans (t+ (x +ₖ y) z) (Q.trans (mod-+ (t+ x y) (Q.refl {toP z}))
      (Q.trans (Q.+-assoc (toP x) (toP y) (toP z)) (Q.sym (Q.trans (t+ x (y +ₖ z)) (mod-+ (Q.refl {toP x}) (t+ y z)))))))
    *-assocₖ : ∀ x y z → (x *ₖ y) *ₖ z ≡ x *ₖ (y *ₖ z)
    *-assocₖ x y z = ≡ₖ (Q.trans (t* (x *ₖ y) z) (Q.trans (mod-* (t* x y) (Q.refl {toP z}))
      (Q.trans (Q.*-assoc (toP x) (toP y) (toP z)) (Q.sym (Q.trans (t* x (y *ₖ z)) (mod-* (Q.refl {toP x}) (t* y z)))))))
    +-identityˡₖ : ∀ x → 0ₖ +ₖ x ≡ x
    +-identityˡₖ x = ≡ₖ (Q.trans (t+ 0ₖ x) (Q.trans (mod-+ (norm-correct []) (Q.refl {toP x})) (Q.+-identityˡ (toP x))))
    +-identityʳₖ : ∀ x → x +ₖ 0ₖ ≡ x
    +-identityʳₖ x = ≡ₖ (Q.trans (t+ x 0ₖ) (Q.trans (mod-+ (Q.refl {toP x}) (norm-correct [])) (Q.+-identityʳ (toP x))))
    -‿inverseˡₖ : ∀ x → (-ₖ x) +ₖ x ≡ 0ₖ
    -‿inverseˡₖ x = ≡ₖ (Q.trans (t+ (-ₖ x) x) (Q.trans (mod-+ (t- x) (Q.refl {toP x})) (Q.trans (Q.-‿inverseˡ (toP x)) (Q.sym (norm-correct [])))))
    -‿inverseʳₖ : ∀ x → x +ₖ (-ₖ x) ≡ 0ₖ
    -‿inverseʳₖ x = ≡ₖ (Q.trans (t+ x (-ₖ x)) (Q.trans (mod-+ (Q.refl {toP x}) (t- x)) (Q.trans (Q.-‿inverseʳ (toP x)) (Q.sym (norm-correct [])))))
    +-commₖ : ∀ x y → x +ₖ y ≡ y +ₖ x
    +-commₖ x y = ≡ₖ (Q.trans (t+ x y) (Q.trans (Q.+-comm (toP x) (toP y)) (Q.sym (t+ y x))))
    *-commₖ : ∀ x y → x *ₖ y ≡ y *ₖ x
    *-commₖ x y = ≡ₖ (Q.trans (t* x y) (Q.trans (Q.*-comm (toP x) (toP y)) (Q.sym (t* y x))))
    *-identityˡₖ : ∀ x → 1ₖ *ₖ x ≡ x
    *-identityˡₖ x = ≡ₖ (Q.trans (t* 1ₖ x) (Q.trans (mod-* (norm-correct (const 1#)) (Q.refl {toP x})) (Q.*-identityˡ (toP x))))
    *-identityʳₖ : ∀ x → x *ₖ 1ₖ ≡ x
    *-identityʳₖ x = ≡ₖ (Q.trans (t* x 1ₖ) (Q.trans (mod-* (Q.refl {toP x}) (norm-correct (const 1#))) (Q.*-identityʳ (toP x))))
    distribˡₖ : ∀ x y z → x *ₖ (y +ₖ z) ≡ (x *ₖ y) +ₖ (x *ₖ z)
    distribˡₖ x y z = ≡ₖ (Q.trans (t* x (y +ₖ z)) (Q.trans (mod-* (Q.refl {toP x}) (t+ y z)) (Q.trans (Q.distribˡ (toP x) (toP y) (toP z))
      (Q.sym (Q.trans (t+ (x *ₖ y) (x *ₖ z)) (mod-+ (t* x y) (t* x z)))))))
    distribʳₖ : ∀ x y z → (y +ₖ z) *ₖ x ≡ (y *ₖ x) +ₖ (z *ₖ x)
    distribʳₖ x y z = ≡ₖ (Q.trans (t* (y +ₖ z) x) (Q.trans (mod-* (t+ y z) (Q.refl {toP x})) (Q.trans (Q.distribʳ (toP x) (toP y) (toP z))
      (Q.sym (Q.trans (t+ (y *ₖ x) (z *ₖ x)) (mod-+ (t* y x) (t* z x)))))))

  isCommutativeRing : IsCommutativeRing _≡_ _+ₖ_ _*ₖ_ -ₖ_ 0ₖ 1ₖ
  isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record { isEquivalence = P.isEquivalence ; ∙-cong = cong₂ _+ₖ_ }
              ; assoc = +-assocₖ }
            ; identity = +-identityˡₖ , +-identityʳₖ }
          ; inverse = -‿inverseˡₖ , -‿inverseʳₖ
          ; ⁻¹-cong = cong -ₖ_ }
        ; comm = +-commₖ }
      ; *-cong = cong₂ _*ₖ_
      ; *-assoc = *-assocₖ
      ; *-identity = *-identityˡₖ , *-identityʳₖ
      ; distrib = distribˡₖ , distribʳₖ }
    ; *-comm = *-commₖ }

  -- Decidable equality.
  _≟ₖ_ : DecidableEquality Elem
  _≟ₖ_ = VecP.≡-dec _≟_

  -- Inverses when f is irreducible.
  module Field {e} (I : Irreducible f e) where
    inverseₖ : ∀ x → x ≢ 0ₖ → ∃ λ y → x *ₖ y ≡ 1ₖ
    inverseₖ x x≢0 = norm b , ≡ₖ (Q.trans (t* x (norm b)) (Q.trans (mod-* (Q.refl {toP x}) (norm-correct b))
      (Q.trans (Q.*-comm (toP x) b) (Q.trans inv (Q.sym (norm-correct (const 1#)))))))
      where
      not-divisible : ¬ (f ∣ toP x)
      not-divisible (divides c e′) = x≢0 (≡ₖ (Q.trans (mod (divides c (≈-trans (+-identityʳₚ (toP x)) e′))) (Q.sym (norm-correct []))))
      b = proj₁ (field-inverse I not-divisible)
      inv : b *ₚ toP x ≈[ f ] const 1#
      inv = proj₂ (field-inverse I not-divisible)
