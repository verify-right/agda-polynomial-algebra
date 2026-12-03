{-# OPTIONS --safe --cubical-compatible #-}
-- Multiplication by X in R[X]/(X^n - t), and the representation of a
-- cyclic vector e of an endomorphism T with Tⁿe = t·e:
--   φ(a) = a₀e + T(a₁e + T(a₂e + ⋯)) = Σᵢ aᵢ Tⁱ e
-- satisfies φ(X·a) = T(φ a). Evaluation of polynomials is the instance
-- M = R, T = (x ·_), e = 1. Only a commutative semiring and a left
-- semimodule are needed.
open import Algebra.Bundles using (CommutativeSemiring)
module Polynomial.Shift {c ℓ} (R : CommutativeSemiring c ℓ)
  (nf : CommutativeSemiring.Carrier R → CommutativeSemiring.Carrier R)
  (nf-correct : ∀ x → CommutativeSemiring._≈_ R (nf x) x) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; initLast)
open import Algebra.Module.Bundles using (LeftSemimodule)
import Algebra.Module.Morphism.Structures as MS
import Algebra.Module.Construct.TensorUnit as TensorUnit
import Relation.Binary.PropositionalEquality as E
open import Polynomial.Vector semiring using (eval; _^_)
open import Polynomial.Push public

-- Multiplication by X in R[X]/(X^n - t).
shift : ∀ {n} → Carrier → Vec Carrier n → Vec Carrier n
shift t a = push (nf (t * final 0# a)) a

module Represent {m ℓm} (M : LeftSemimodule semiring m ℓm)
  (T : LeftSemimodule.Carrierᴹ M → LeftSemimodule.Carrierᴹ M)
  (linear : MS.LeftSemimoduleMorphisms.IsLeftSemimoduleHomomorphism
    (LeftSemimodule.rawLeftSemimodule M) (LeftSemimodule.rawLeftSemimodule M) T)
  (e : LeftSemimodule.Carrierᴹ M) where

  open LeftSemimodule M
  open MS.LeftSemimoduleMorphisms.IsLeftSemimoduleHomomorphism linear
  open import Relation.Binary.Reasoning.Setoid ≈ᴹ-setoid

  T^[_] : ℕ → Carrierᴹ → Carrierᴹ
  T^[ zero ] v = v
  T^[ suc k ] v = T (T^[ k ] v)

  -- φ a = Σᵢ aᵢ Tⁱ e, in Horner form.
  φ : ∀ {n} → Vec Carrier n → Carrierᴹ
  φ [] = 0ᴹ
  φ (a ∷ as) = a *ₗ e +ᴹ T (φ as)

  pow-scalar : ∀ k r v → T^[ k ] (r *ₗ v) ≈ᴹ r *ₗ T^[ k ] v
  pow-scalar zero r v = ≈ᴹ-refl
  pow-scalar (suc k) r v = ≈ᴹ-trans (⟦⟧-cong (pow-scalar k r v)) (*ₗ-homo r (T^[ k ] v))

  -- Appending y at degree k adds y Tᵏ e.
  φ-snoc : ∀ {k} (ys : Vec Carrier k) y → φ (ys ∷ʳ y) ≈ᴹ φ ys +ᴹ T^[ k ] (y *ₗ e)
  φ-snoc [] y = begin
    y *ₗ e +ᴹ T 0ᴹ    ≈⟨ +ᴹ-congˡ 0ᴹ-homo ⟩
    y *ₗ e +ᴹ 0ᴹ      ≈⟨ +ᴹ-comm _ _ ⟩
    0ᴹ +ᴹ y *ₗ e      ∎
  φ-snoc {suc k} (a ∷ ys) y = begin
    a *ₗ e +ᴹ T (φ (ys ∷ʳ y))                       ≈⟨ +ᴹ-congˡ (⟦⟧-cong (φ-snoc ys y)) ⟩
    a *ₗ e +ᴹ T (φ ys +ᴹ T^[ k ] (y *ₗ e))          ≈⟨ +ᴹ-congˡ (+ᴹ-homo _ _) ⟩
    a *ₗ e +ᴹ (T (φ ys) +ᴹ T^[ suc k ] (y *ₗ e))    ≈⟨ +ᴹ-assoc _ _ _ ⟨
    (a *ₗ e +ᴹ T (φ ys)) +ᴹ T^[ suc k ] (y *ₗ e)    ∎

  -- If Tⁿe = t·e, then φ intertwines multiplication by X with T.
  represent-snoc : ∀ {k} t (ys : Vec Carrier k) y → T^[ suc k ] e ≈ᴹ t *ₗ e →
    φ (shift t (ys ∷ʳ y)) ≈ᴹ T (φ (ys ∷ʳ y))
  represent-snoc {k} t ys y root rewrite final-snoc 0# ys y | push-snoc (nf (t * y)) ys y = begin
    nf (t * y) *ₗ e +ᴹ T (φ ys)                    ≈⟨ +ᴹ-comm _ _ ⟩
    T (φ ys) +ᴹ nf (t * y) *ₗ e                    ≈⟨ +ᴹ-congˡ (*ₗ-congʳ (trans (nf-correct _) (*-comm t y))) ⟩
    T (φ ys) +ᴹ (y * t) *ₗ e                       ≈⟨ +ᴹ-congˡ (*ₗ-assoc y t e) ⟩
    T (φ ys) +ᴹ y *ₗ (t *ₗ e)                      ≈⟨ +ᴹ-congˡ (*ₗ-congˡ root) ⟨
    T (φ ys) +ᴹ y *ₗ T^[ suc k ] e                 ≈⟨ +ᴹ-congˡ (pow-scalar (suc k) y e) ⟨
    T (φ ys) +ᴹ T^[ suc k ] (y *ₗ e)               ≈⟨ +ᴹ-homo _ _ ⟨
    T (φ ys +ᴹ T^[ k ] (y *ₗ e))                   ≈⟨ ⟦⟧-cong (φ-snoc ys y) ⟨
    T (φ (ys ∷ʳ y))                                ∎

  represent : ∀ {n} t (a : Vec Carrier n) → T^[ n ] e ≈ᴹ t *ₗ e → φ (shift t a) ≈ᴹ T (φ a)
  represent {zero} t [] root = ≈ᴹ-sym 0ᴹ-homo
  represent {suc n} t a root with initLast a
  ... | ys , y , E.refl = represent-snoc t ys y root

  represent-pow : ∀ {n} k t (a : Vec Carrier n) → T^[ n ] e ≈ᴹ t *ₗ e →
    φ (iterate (shift t) k a) ≈ᴹ T^[ k ] (φ a)
  represent-pow zero t a root = ≈ᴹ-refl
  represent-pow (suc k) t a root =
    ≈ᴹ-trans (represent t (iterate (shift t) k a) root) (⟦⟧-cong (represent-pow k t a root))

-- Evaluation is the representation in the regular module.
module Evaluation (x : Carrier) where
  private
    times-x : MS.LeftSemimoduleMorphisms.IsLeftSemimoduleHomomorphism
      (LeftSemimodule.rawLeftSemimodule (TensorUnit.leftSemimodule {R = semiring}))
      (LeftSemimodule.rawLeftSemimodule (TensorUnit.leftSemimodule {R = semiring})) (x *_)
    times-x = record
      { +ᴹ-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = *-cong refl }
          ; homo = distribˡ x }
        ; ε-homo = zeroʳ x }
      ; *ₗ-homo = λ r v → trans (sym (*-assoc x r v)) (trans (*-cong (*-comm x r) refl) (*-assoc r x v)) }
  open Represent TensorUnit.leftSemimodule (x *_) times-x 1# public

  φ-eval : ∀ {n} (a : Vec Carrier n) → φ a ≈ eval a x
  φ-eval [] = refl
  φ-eval (a ∷ as) = +-cong (*-identityʳ a) (*-cong refl (φ-eval as))

  pow-one : ∀ k → T^[ k ] 1# ≈ x ^ k
  pow-one zero = refl
  pow-one (suc k) = *-cong refl (pow-one k)

  -- At a root of X^n - t, evaluation turns multiplication by X into multiplication by x.
  eval-shift : ∀ {n} t (a : Vec Carrier n) → x ^ n ≈ t → eval (shift t a) x ≈ x * eval a x
  eval-shift {n} t a root = trans (sym (φ-eval (shift t a)))
    (trans (represent t a (trans (pow-one n) (trans root (sym (*-identityʳ t)))))
      (*-cong refl (φ-eval a)))
