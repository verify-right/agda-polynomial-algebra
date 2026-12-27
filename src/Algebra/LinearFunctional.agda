{-# OPTIONS --safe --without-K #-}
-- Linear functionals on functions with values in a semiring R, and their composition.
--
-- A functional S : (I → R) → R is linear on P ⊆ I when S f depends only on the values of f on P, S (f + g) = S f + S g
-- and S (x · f) = x · S f (`IsLinear`). Evaluation at a point is linear (`point`), and linear functionals compose:
--     (S ⊗ T) f = S (λ i → T i (λ j → f (i , j)))                                          (`compose`).
-- So a nested sum is linear because each of its sums is. These are the unit and the composition of the
-- continuation monad X ↦ ((X → R) → R), restricted to linear functionals.
--
-- S is central when it commutes with every linear functional T:
--     T (λ j → S (λ i → F i j)) = S (λ i → T (F i))                                        (`Central`).
-- Points and finite sums are central, and central functionals compose (`compose-central`); this contains the exchange
-- of two finite sums. Not every linear functional is central, for instance a limit and an infinite sum.
open import Algebra.Bundles using (Semiring)
module Algebra.LinearFunctional {c ℓ} (R : Semiring c ℓ) where

open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Algebra.BoundedSum using (IsSum; hom; module CommutativeLaws)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _<_)
open import Data.Product.Base using (_×_; _,_; Σ; uncurry)
open import Data.Unit.Base using (⊤)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open Semiring R renaming (refl to ≈-refl) hiding (zero)
open import Algebra.Properties.Semiring.Sum R using (sum; sum-cong-≋; ∑-distrib-+; *-distribˡ-sum)

private variable
  a b p q : Level
  I J : Set a

Functional : Set a → Set (a ⊔ c)
Functional I = (I → Carrier) → Carrier

record IsLinear {I : Set a} (P : I → Set p) (S : Functional I) : Set (a ⊔ p ⊔ c ⊔ ℓ) where
  field
    local   : ∀ {f g} → (∀ i → P i → f i ≈ g i) → S f ≈ S g
    +-homo  : ∀ f g → S (λ i → f i + g i) ≈ S f + S g
    scale   : ∀ x f → S (λ i → x * f i) ≈ x * S f

  vanishes : ∀ {f} → (∀ i → P i → f i ≈ 0#) → S f ≈ 0#
  vanishes h = trans (local (λ i Pi → trans (h i Pi) (sym (zeroˡ 0#)))) (trans (scale 0# (λ _ → 0#)) (zeroˡ _))

open IsLinear

Central : ∀ b q {I : Set a} → Functional I → Set _
Central b q {I} S = ∀ {J : Set b} {Q : J → Set q} {T} → IsLinear Q T → (F : I → J → Carrier) →
  T (λ j → S (λ i → F i j)) ≈ S (λ i → T (F i))

------------------------------------------------------------------------
-- Points and composition

point : (i : I) → IsLinear (i ≡_) (λ f → f i)
point i = record { local = λ h → h i refl ; +-homo = λ _ _ → ≈-refl ; scale = λ _ _ → ≈-refl }

-- Restriction along a map h : J → I.
pull : ∀ {I : Set a} {J : Set b} {P : I → Set p} {Q : J → Set q} {S} (h : I → J) → (∀ i → P i → Q (h i)) → IsLinear P S →
  IsLinear Q (λ f → S (f ∘ h))
pull h P⇒Q s = record { local = λ e → local s (λ i Pi → e (h i) (P⇒Q i Pi)) ; +-homo = λ f g → +-homo s _ _
  ; scale = λ x f → scale s x _ }

_⊗_ : {J : I → Set b} → Functional I → (∀ i → Functional (J i)) → Functional (Σ I J)
(S ⊗ T) f = S (λ i → T i (λ j → f (i , j)))

module _ {I : Set a} {J : I → Set b} {S : Functional I} {T : ∀ i → Functional (J i)} where

  compose : {P : I → Set p} {Q : ∀ i → J i → Set q} → IsLinear P S → (∀ i → IsLinear (Q i) (T i)) →
    IsLinear (λ (i , j) → P i × Q i j) (S ⊗ T)
  compose s t = record
    { local  = λ h → local s (λ i Pi → local (t i) (λ j Qj → h (i , j) (Pi , Qj)))
    ; +-homo = λ f g → trans (local s (λ i _ → +-homo (t i) _ _)) (+-homo s _ _)
    ; scale  = λ x f → trans (local s (λ i _ → scale (t i) x _)) (scale s x _) }

  compose-central : ∀ {P : I → Set p} → IsLinear P S → Central b q S → (∀ i → Central b q (T i)) → Central b q (S ⊗ T)
  compose-central s cS cT u F = trans (cS u _) (local s (λ i _ → cT i u _))

------------------------------------------------------------------------
-- Finite sums

-- A sum over 0, …, n−1 given by its computation rules is linear on i < n.
bounded : ∀ {S} → IsSum +-monoid S → ∀ n → IsLinear (_< n) (S n)
bounded s n = record { local = Laws.cong n ; +-homo = Laws.∙-homo n
  ; scale = λ x f → sym (hom +-monoid +-monoid s s (record { isMagmaHomomorphism = record
      { isRelHomomorphism = record { cong = *-congˡ } ; homo = distribˡ x } ; ε-homo = zeroʳ x }) n f) }
  where module Laws = CommutativeLaws +-commutativeMonoid s

bounded-central : ∀ {S} → IsSum +-monoid S → ∀ n → Central b q (S n)
bounded-central s zero t F = trans (vanishes t (λ j _ → IsSum.at-zero s _)) (sym (IsSum.at-zero s _))
bounded-central s (suc n) t F = trans (local t (λ j _ → IsSum.at-suc s n _)) (trans (+-homo t _ _)
  (trans (+-congʳ (bounded-central s n t F)) (sym (IsSum.at-suc s n _))))

-- The standard library's sum over Fin n.
finite : ∀ n → IsLinear {I = Fin n} (λ _ → ⊤) sum
finite n = record { local = λ h → sum-cong-≋ (λ i → h i _) ; +-homo = ∑-distrib-+ ; scale = λ x f → sym (*-distribˡ-sum x f) }

finite-central : ∀ n → Central b q {I = Fin n} sum
finite-central zero t F = vanishes t (λ _ _ → ≈-refl)
finite-central (suc n) t F = trans (+-homo t _ _) (+-congˡ (finite-central n t (λ i → F (suc i))))

-- A linear functional commutes with linear combinations.
combination : ∀ {J : Set b} {Q : J → Set q} {T} → IsLinear Q T → ∀ {n} (x : Fin n → Carrier) (F : Fin n → J → Carrier) →
  T (λ j → sum (λ i → x i * F i j)) ≈ sum (λ i → x i * T (F i))
combination t {n} x F = trans (finite-central n t (λ i j → x i * F i j)) (sum-cong-≋ (λ i → scale t (x i) (F i)))
