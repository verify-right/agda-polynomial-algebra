{-# OPTIONS --safe --without-K #-}
-- Commutative rings on Fin n given by operation tables.
--
-- For a concrete n every ring law is a statement about finitely many
-- elements with decidable equality, so it is decided by exhaustive
-- evaluation (`laws?`), and `from-yes` turns the decision into a proof.
-- `ring` packages the laws as a standard-library `CommutativeRing` with
-- propositional equality. `modular k` is the table of ℤ/(k+1).
-- Intended for small concrete examples; the cost grows like n³.
-- Related: agda-number-theory 616ead0, src/Modular/Ring.agda (ℤ/pℤ on ℕ
--   representatives with modular equality, proved for all moduli).
module Ring.FiniteTable where

open import Level using (0ℓ)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.DivMod using (_mod_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Decidable using (Dec; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; isEquivalence)
open import Algebra.Bundles using (CommutativeRing)

record Table (n : ℕ) : Set where
  field
    _+_ _*_ : Fin n → Fin n → Fin n
    -_ : Fin n → Fin n
    0# 1# : Fin n

module _ {n} (T : Table n) where
  open Table T

  Laws : Set
  Laws = (∀ x y z → (x + y) + z ≡ x + (y + z)) × (∀ x → 0# + x ≡ x) × (∀ x → x + 0# ≡ x)
       × (∀ x → (- x) + x ≡ 0#) × (∀ x → x + (- x) ≡ 0#) × (∀ x y → x + y ≡ y + x)
       × (∀ x y z → (x * y) * z ≡ x * (y * z)) × (∀ x → 1# * x ≡ x) × (∀ x → x * 1# ≡ x)
       × (∀ x y → x * y ≡ y * x)
       × (∀ x y z → x * (y + z) ≡ (x * y) + (x * z)) × (∀ x y z → (y + z) * x ≡ (y * x) + (z * x))

  private
    all₁ : ∀ {P : Fin n → Set} → (∀ x → Dec (P x)) → Dec (∀ x → P x)
    all₁ = all?
    all₂ : ∀ {P : Fin n → Fin n → Set} → (∀ x y → Dec (P x y)) → Dec (∀ x y → P x y)
    all₂ P? = all? (λ x → all? (P? x))
    all₃ : ∀ {P : Fin n → Fin n → Fin n → Set} → (∀ x y z → Dec (P x y z)) → Dec (∀ x y z → P x y z)
    all₃ P? = all? (λ x → all₂ (P? x))

  laws? : Dec Laws
  laws? = all₃ (λ x y z → (x + y) + z ≟ x + (y + z)) ×? all₁ (λ x → 0# + x ≟ x) ×? all₁ (λ x → x + 0# ≟ x)
       ×? all₁ (λ x → (- x) + x ≟ 0#) ×? all₁ (λ x → x + (- x) ≟ 0#) ×? all₂ (λ x y → x + y ≟ y + x)
       ×? all₃ (λ x y z → (x * y) * z ≟ x * (y * z)) ×? all₁ (λ x → 1# * x ≟ x) ×? all₁ (λ x → x * 1# ≟ x)
       ×? all₂ (λ x y → x * y ≟ y * x)
       ×? all₃ (λ x y z → x * (y + z) ≟ (x * y) + (x * z)) ×? all₃ (λ x y z → (y + z) * x ≟ (y * x) + (z * x))

  ring : Laws → CommutativeRing 0ℓ 0ℓ
  ring (+-assoc , +-idˡ , +-idʳ , -invˡ , -invʳ , +-comm , *-assoc , *-idˡ , *-idʳ , *-comm , distˡ , distʳ) = record
    { Carrier = Fin n ; _≈_ = _≡_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0# ; 1# = 1#
    ; isCommutativeRing = record
      { isRing = record
        { +-isAbelianGroup = record
          { isGroup = record
            { isMonoid = record
              { isSemigroup = record { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _+_ } ; assoc = +-assoc }
              ; identity = +-idˡ , +-idʳ }
            ; inverse = -invˡ , -invʳ
            ; ⁻¹-cong = cong -_ }
          ; comm = +-comm }
        ; *-cong = cong₂ _*_
        ; *-assoc = *-assoc
        ; *-identity = *-idˡ , *-idʳ
        ; distrib = distˡ , distʳ }
      ; *-comm = *-comm } }

-- ℤ/(k+1).
modular : ∀ k → Table (suc k)
modular k = record
  { _+_ = λ x y → (toℕ x ℕ.+ toℕ y) mod suc k
  ; _*_ = λ x y → (toℕ x ℕ.* toℕ y) mod suc k
  ; -_ = λ x → (suc k ℕ.∸ toℕ x) mod suc k
  ; 0# = 0 mod suc k
  ; 1# = 1 mod suc k }
