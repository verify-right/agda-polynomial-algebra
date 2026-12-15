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
import Polynomial.ListEval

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

------------------------------------------------------------------------
-- Constants form a ring homomorphism R → R[X], hence `embed n : R → Multi R n` is one.

import Polynomial.ListRing as LR
import Algebra.Morphism.Construct.Composition as Comp

const-hom : ∀ (Q : CommutativeRing c ℓ) → IsRingHomomorphism (CommutativeRing.rawRing Q) (CommutativeRing.rawRing (polyRing Q)) (LR.const Q)
const-hom Q = M.isRingHom
  where
  module Q = CommutativeRing Q
  module L = LR Q
  module M = MkHom Q (polyRing Q) (LR.const Q)
    (λ e → L.cons-cong e L.≈-refl) (λ x y → L.≈-refl)
    (λ x y → L.≈-trans (L.cons-cong (Q.*-comm x y) L.≈-refl) (L.≈-sym (L.*-const (LR.const Q x) y)))
    L.≈-refl

embed-hom : ∀ n → IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing (Multi n)) (embed n)
embed-hom zero = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = λ e → e } ; homo = λ x y → CommutativeRing.refl R }
        ; ε-homo = CommutativeRing.refl R }
      ; *-homo = λ x y → CommutativeRing.refl R }
    ; 1#-homo = CommutativeRing.refl R }
  ; -‿homo = λ x → CommutativeRing.refl R }
embed-hom (suc n) = Comp.isRingHomomorphism (CommutativeRing.trans (polyRing (Multi n))) (embed-hom n) (const-hom (Multi n))

------------------------------------------------------------------------
-- Evaluation in a commutative ring S along a ring homomorphism φ : R → S.

module Eval {c′ ℓ′} (S : CommutativeRing c′ ℓ′) (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (φ-hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) φ) where

  private module S = CommutativeRing S

  -- ev n p ρ = p(ρ), and `ev-hom n ρ` says ρ ↦ ev is a ring homomorphism.
  ev : ∀ n → Poly n → (Fin n → S.Carrier) → S.Carrier
  ev-hom : ∀ n (ρ : Fin n → S.Carrier) → IsRingHomomorphism (CommutativeRing.rawRing (Multi n)) S.rawRing (λ p → ev n p ρ)

  ev zero p ρ = φ p
  ev (suc n) p ρ = evalφ p (ρ fz)
    where module L = Polynomial.ListEval (Multi n) S (λ q → ev n q (λ i → ρ (fs i))) (ev-hom n (λ i → ρ (fs i)))
          evalφ = L.evalφ

  ev-hom zero ρ = φ-hom
  ev-hom (suc n) ρ = mk
    where
    module L = Polynomial.ListEval (Multi n) S (λ q → ev n q (λ i → ρ (fs i))) (ev-hom n (λ i → ρ (fs i)))
    module H = IsRingHomomorphism (ev-hom n (λ i → ρ (fs i)))
    module M = MkHom (Multi (suc n)) S (λ p → L.evalφ p (ρ fz)) (λ {p} {q} e → L.evalφ-cong (ρ fz) e) (λ p q → L.evalφ-+ p q (ρ fz))
      (λ p q → L.evalφ-* p q (ρ fz)) (S.trans (L.evalφ-const (CommutativeRing.1# (Multi n)) (ρ fz)) H.1#-homo)
    mk = M.isRingHom

  ev-var : ∀ {n} (i : Fin n) (ρ : Fin n → S.Carrier) → ev n (var i) ρ S.≈ ρ i
  ev-var {suc n} fz ρ = L.evalφ-X (ρ fz)
    where module L = Polynomial.ListEval (Multi n) S (λ q → ev n q (λ i → ρ (fs i))) (ev-hom n (λ i → ρ (fs i)))
  ev-var {suc n} (fs i) ρ = S.trans (L.evalφ-const (var i) (ρ fz)) (ev-var i (λ j → ρ (fs j)))
    where module L = Polynomial.ListEval (Multi n) S (λ q → ev n q (λ i → ρ (fs i))) (ev-hom n (λ i → ρ (fs i)))

  ev-embed : ∀ n (a : CommutativeRing.Carrier R) (ρ : Fin n → S.Carrier) → ev n (embed n a) ρ S.≈ φ a
  ev-embed zero a ρ = S.refl
  ev-embed (suc n) a ρ = S.trans (L.evalφ-const (embed n a) (ρ fz)) (ev-embed n a (λ j → ρ (fs j)))
    where module L = Polynomial.ListEval (Multi n) S (λ q → ev n q (λ i → ρ (fs i))) (ev-hom n (λ i → ρ (fs i)))

  -- Uniqueness: a ring homomorphism h out of Multi n that agrees with φ on constants and with ρ on variables is `ev`.
  uniq : ∀ n (ρ : Fin n → S.Carrier) (h : Poly n → S.Carrier)
    → IsRingHomomorphism (CommutativeRing.rawRing (Multi n)) S.rawRing h
    → (∀ a → h (embed n a) S.≈ φ a) → (∀ i → h (var i) S.≈ ρ i)
    → ∀ p → h p S.≈ ev n p ρ
  uniq zero ρ h hh hc hv p = hc p
  uniq (suc n) ρ h hh hc hv p = go p
    where
    module Hh = IsRingHomomorphism hh
    module L = Polynomial.ListEval (Multi n) S (λ q → ev n q (λ i → ρ (fs i))) (ev-hom n (λ i → ρ (fs i)))
    -- h ∘ const is a homomorphism out of Multi n, agreeing with φ on constants and with ρ ∘ fs on variables.
    hc′ : IsRingHomomorphism (CommutativeRing.rawRing (Multi n)) S.rawRing (λ q → h (q ∷ []))
    hc′ = Comp.isRingHomomorphism S.trans (const-hom (Multi n)) hh
    base : ∀ q → h (q ∷ []) S.≈ ev n q (λ i → ρ (fs i))
    base = uniq n (λ i → ρ (fs i)) (λ q → h (q ∷ [])) hc′ hc (λ i → hv (fs i))
    go : ∀ q → h q S.≈ L.evalφ q (ρ fz)
    go [] = Hh.0#-homo
    go (a ∷ q) = S.trans (Hh.⟦⟧-cong (cons-decompose′ a q))
      (S.trans (Hh.+-homo _ _) (S.+-cong (base a) (S.trans (Hh.*-homo _ _) (S.*-cong (hv fz) (go q)))))
      where cons-decompose′ = Polynomial.ListRing.cons-decompose (Multi n)

------------------------------------------------------------------------
-- Substitution p(σ₀,…,σ_{n−1}) of polynomials for the variables, and its laws.

module E (m : ℕ) = Eval (Multi m) (embed m) (embed-hom m)

-- Equality in Multi m.
≈ᵐ : ∀ m → Poly m → Poly m → Set ℓ
≈ᵐ m = CommutativeRing._≈_ (Multi m)

subst : ∀ n m → Poly n → (Fin n → Poly m) → Poly m
subst n m p σ = E.ev m n p σ

subst-hom : ∀ n m (σ : Fin n → Poly m) →
  IsRingHomomorphism (CommutativeRing.rawRing (Multi n)) (CommutativeRing.rawRing (Multi m)) (λ p → subst n m p σ)
subst-hom n m σ = E.ev-hom m n σ

subst-var : ∀ n m (σ : Fin n → Poly m) (i : Fin n) → ≈ᵐ m (subst n m (var i) σ) (σ i)
subst-var n m σ i = E.ev-var m i σ

subst-embed : ∀ n m (σ : Fin n → Poly m) a → ≈ᵐ m (subst n m (embed n a) σ) (embed m a)
subst-embed n m σ a = E.ev-embed m n a σ

-- Substitution is functorial: p(σ)(τ) = p(σ(τ)).
subst-subst : ∀ n m k (p : Poly n) (σ : Fin n → Poly m) (τ : Fin m → Poly k) →
  ≈ᵐ k (subst m k (subst n m p σ) τ) (subst n k p (λ i → subst m k (σ i) τ))
subst-subst n m k p σ τ = E.uniq k n (λ i → subst m k (σ i) τ) h hh hc hv p
  where
  h : Poly n → Poly k
  h q = subst m k (subst n m q σ) τ
  hh : IsRingHomomorphism (CommutativeRing.rawRing (Multi n)) (CommutativeRing.rawRing (Multi k)) h
  hh = Comp.isRingHomomorphism (CommutativeRing.trans (Multi k)) (subst-hom n m σ) (subst-hom m k τ)
  hc : ∀ a → ≈ᵐ k (h (embed n a)) (embed k a)
  hc a = CommutativeRing.trans (Multi k) (IsRingHomomorphism.⟦⟧-cong (subst-hom m k τ) (subst-embed n m σ a)) (subst-embed m k τ a)
  hv : ∀ i → ≈ᵐ k (h (var i)) (subst m k (σ i) τ)
  hv i = IsRingHomomorphism.⟦⟧-cong (subst-hom m k τ) (subst-var n m σ i)
