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

open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Polynomial.MkHom
import Algebra.Properties.Group as GroupProps

------------------------------------------------------------------------
-- Constants form a ring homomorphism R → R[X], hence `embed n : R → Multi R n` is one.

import Polynomial.ListRing as LR
import Algebra.Morphism.Construct.Composition as Comp
import Algebra.Morphism.Construct.Identity as Id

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

  -- Evaluation depends only on the values of the assignment, up to ≈.
  ev-ρ-cong : ∀ n (ρ ρ′ : Fin n → S.Carrier) → (∀ i → ρ′ i S.≈ ρ i) → ∀ p → ev n p ρ′ S.≈ ev n p ρ
  ev-ρ-cong n ρ ρ′ e p = uniq n ρ (λ q → ev n q ρ′) (ev-hom n ρ′) (λ a → ev-embed n a ρ′) (λ i → S.trans (ev-var i ρ′) (e i)) p

-- Fusion: a ring homomorphism h : S → T after evaluation in S is evaluation in T. As `ev` is the fold of the
-- free commutative R-algebra on n variables, this is the fusion law of that fold.
module Fusion {c₁ ℓ₁ c₂ ℓ₂} (S : CommutativeRing c₁ ℓ₁) (T : CommutativeRing c₂ ℓ₂)
  {φ : CommutativeRing.Carrier R → CommutativeRing.Carrier S} (φ-hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) φ)
  {ψ : CommutativeRing.Carrier R → CommutativeRing.Carrier T} (ψ-hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing T) ψ)
  {h : CommutativeRing.Carrier S → CommutativeRing.Carrier T} (h-hom : IsRingHomomorphism (CommutativeRing.rawRing S) (CommutativeRing.rawRing T) h)
  (h-φ : ∀ a → CommutativeRing._≈_ T (h (φ a)) (ψ a)) where

  private
    module S = CommutativeRing S
    module T = CommutativeRing T
    module H = IsRingHomomorphism h-hom
    module ES = Eval S φ φ-hom
    module ET = Eval T ψ ψ-hom

  fusion : ∀ n {ρ : Fin n → S.Carrier} {σ : Fin n → T.Carrier} → (∀ i → h (ρ i) T.≈ σ i) →
    ∀ p → h (ES.ev n p ρ) T.≈ ET.ev n p σ
  fusion n {ρ} {σ} e = ET.uniq n σ (λ q → h (ES.ev n q ρ)) (Comp.isRingHomomorphism T.trans (ES.ev-hom n ρ) h-hom)
    (λ a → T.trans (H.⟦⟧-cong (ES.ev-embed n a ρ)) (h-φ a)) (λ i → T.trans (H.⟦⟧-cong (ES.ev-var i ρ)) (e i))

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

-- Substitution is associative: p(σ)(τ) = p(σ(τ)).
subst-subst : ∀ n m k (p : Poly n) (σ : Fin n → Poly m) (τ : Fin m → Poly k) →
  ≈ᵐ k (subst m k (subst n m p σ) τ) (subst n k p (λ i → subst m k (σ i) τ))
subst-subst n m k p σ τ = Fusion.fusion (Multi m) (Multi k) (embed-hom m) (embed-hom k) (subst-hom m k τ) (subst-embed m k τ)
  n (λ i → CommutativeRing.refl (Multi k)) p

-- Substituting each variable for itself changes nothing. With `subst-var` and `subst-subst`, polynomials are
-- a relative monad on Fin : ℕ → Set.
subst-identity : ∀ n (p : Poly n) → ≈ᵐ n (subst n n p var) p
subst-identity n p = sym (E.uniq n n var (λ q → q) (Id.isRingHomomorphism _ refl) (λ a → refl) (λ i → refl) p)
  where open CommutativeRing (Multi n) using (refl; sym)
