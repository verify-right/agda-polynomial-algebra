{-# OPTIONS --safe --without-K #-}
-- Squarefreeness and nonconstancy under a ring homomorphism φ : A → B of commutative rings.
--
-- Let f ∈ A[X] have a Bézout certificate 1 = s·f + t·f′ (`Coprime f f′`). Then φ maps the
-- certificate to one for φf, since φ commutes with the formal derivative (`map-′`). Hence
-- h² ∣ φf implies h ∣ 1 (`squarefree-map`, from `coprime⇒squarefree`). Over a field A,
-- a nonzero coefficient of f of positive degree stays nonzero under φ (`nonconstant-map`).
-- Only φ's additivity, multiplicativity and unit law are used, so no factorisation is preserved.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
import Polynomial.MkHom as MH
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Algebra.Polynomial.SquarefreeBaseChange
  {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isA : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  {B : Set} {_⊞_ _⊠_ : B → B → B} {⊟_ : B → B} {𝟘ᴮ 𝟙ᴮ : B}
  (isB : IsCommutativeRing _≡_ _⊞_ _⊠_ ⊟_ 𝟘ᴮ 𝟙ᴮ)
  (φ : A → B)
  (φ-⊕ : ∀ x y → φ (x ⊕ y) ≡ φ x ⊞ φ y)
  (φ-⊗ : ∀ x y → φ (x ⊗ y) ≡ φ x ⊠ φ y)
  (φ-1 : φ 𝟙 ≡ 𝟙ᴮ) where

RA : CommutativeRing _ _
RA = record { isCommutativeRing = isA }

RB : CommutativeRing _ _
RB = record { isCommutativeRing = isB }

open MH.MkHom RA RB φ (cong φ) φ-⊕ φ-⊗ φ-1 using (isRingHom)

hom : IsRingHomomorphism (CommutativeRing.rawRing RA) (CommutativeRing.rawRing RB) φ
hom = isRingHom

import Polynomial.Map RA RB φ hom as M
import Algebra.Polynomial.Base isA as PA
import Algebra.Polynomial.Base isB as PB
import Algebra.Polynomial.Derivative isA as DA
import Algebra.Polynomial.Derivative isB as DB
import Algebra.Polynomial.Congruence isA as CA
import Algebra.Polynomial.Congruence isB as CB
import Algebra.Polynomial.DiscriminantSquarefree isB as SB
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring RA) renaming (_×_ to _×ᴬ_)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring RB) renaming (_×_ to _×ᴮ_)

private
  open IsRingHomomorphism hom using (0#-homo)

  -- φ(k·x) = k·φ(x) for k ∈ ℕ.
  φ-× : ∀ k x → φ (k ×ᴬ x) ≡ k ×ᴮ φ x
  φ-× zero x = 0#-homo
  φ-× (suc k) x = trans (φ-⊕ x (k ×ᴬ x)) (cong (λ z → φ x ⊞ z) (φ-× k x))

------------------------------------------------------------------------
-- Equality helper and φ on polynomials.

eqP : ∀ {p q} → p ≡ q → p PB.≈ₚ q
eqP refl = PB.≈-refl

-- The coefficientwise image of a polynomial over A.
mapP : List A → PB.Poly
mapP = M.mapP

-- The formal derivative commutes with coefficientwise maps.
map-′ : ∀ p → M.mapP (p DA.′) PB.≈ₚ (M.mapP p) DB.′
map-′ p = PB.coeffs λ n → trans (M.map-coeff (p DA.′) n)
  (trans (cong φ (DA.coeff-deriv p n))
  (trans (φ-× (suc n) (PA.coeff p (suc n)))
  (trans (cong (λ z → suc n ×ᴮ z) (sym (M.map-coeff p (suc n))))
         (sym (DB.coeff-deriv (M.mapP p) n)))))

-- φ maps a Bézout certificate 1 = s·f + t·f′ to 1 = φs·φf + φt·(φf)′.
bezout-map : ∀ {f s t} → PA.const 𝟙 PA.≈ₚ s PA.*ₚ f PA.+ₚ t PA.*ₚ (f DA.′) →
  PB.const 𝟙ᴮ PB.≈ₚ (M.mapP s PB.*ₚ M.mapP f PB.+ₚ M.mapP t PB.*ₚ ((M.mapP f) DB.′))
bezout-map {f} {s} {t} e = PB.≈-trans (eqP (sym (cong PB.const φ-1)))
  (PB.≈-trans (PB.≈-sym (M.map-const 𝟙))
  (PB.≈-trans (M.map-cong e)
  (PB.≈-trans (M.map-+ (s PA.*ₚ f) (t PA.*ₚ (f DA.′)))
  (PB.+-cong (M.map-* s f)
    (PB.≈-trans (M.map-* t (f DA.′)) (PB.*-congʳ (M.mapP t) (map-′ f)))))))

-- Squarefreeness: h² ∣ φf implies h ∣ 1.
squarefree-map : ∀ {f} → CA.Coprime f (f DA.′) → ∀ {h} → h PB.*ₚ h PB.∣ M.mapP f → h PB.∣ PB.const 𝟙ᴮ
squarefree-map {f} (CA.bezout-data s t e) =
  SB.coprime⇒squarefree (CB.bezout-data (M.mapP s) (M.mapP t) (bezout-map {f} {s} {t} e))

------------------------------------------------------------------------
-- Nonconstancy over a field: a nonzero coefficient of positive degree stays nonzero.

-- φ(c) = 0 forces c = 0 when A is a field and 𝟙 ≢ 𝟘 in A.
φ-nonzero : (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) → 𝟙ᴮ ≢ 𝟘ᴮ →
  ∀ {c} → c ≢ 𝟘 → φ c ≢ 𝟘ᴮ
φ-nonzero inverse nt {c} c≢0 φc≡0 with inverse c c≢0
... | (y , cy≡1) = nt (trans (sym φ-1) (trans (cong φ (sym cy≡1))
  (trans (φ-⊗ c y) (trans (cong (λ z → z ⊠ φ y) φc≡0) (CommutativeRing.zeroˡ RB (φ y))))))

-- Nonconstancy: some coefficient of positive degree is nonzero. It passes from f to φf.
nonconstant-map : (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) → 𝟙ᴮ ≢ 𝟘ᴮ →
  ∀ {f} → (∃ λ k → PA.coeff f (suc k) ≢ 𝟘) → ∃ λ k → PB.coeff (M.mapP f) (suc k) ≢ 𝟘ᴮ
nonconstant-map inverse nt {f} (k , nz) = k , λ z → φ-nonzero inverse nt nz (trans (sym (M.map-coeff f (suc k))) z)
