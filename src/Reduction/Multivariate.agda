{-# OPTIONS --safe --without-K #-}
-- Reduction of a multivariate polynomial in one chosen variable modulo G^r, G ∈ R[X] monic of degree d.
-- Polynomials in n variables are `Polynomial.Multivariate.Poly R n` (iterated lists; x₀ outermost).
--   * `liftAt i P`: the univariate P read as a polynomial in the variable xᵢ;
--   * `reduceAt i`, `quotientAt i`: remainder and quotient in xᵢ;
--   * `idealAt`: F = Qᵢ·(G^r in xᵢ) + F̄ in R[x₀,…,x_{n−1}], with explicit Qᵢ;
--   * `boundAt`: F̄ has degree < r·d in xᵢ (`DegAt i (r·d)`: every coefficient list in xᵢ has length r·d).
-- The outer variable is `Reduction.PowerRemainder` over the coefficient ring; inner variables act coefficientwise.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.Multivariate {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base as L using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Relation.Binary.PropositionalEquality as P
open import Level using (Lift; lift)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Polynomial.Multivariate R using (Multi; Poly; embed; embed-hom)
import Polynomial.ListRing as LR
import Polynomial.ListTaylor as LT
import Polynomial.MixedRadixBasis as MRB
import Reduction.PowerRemainder as PR

private
  module Rg = CommutativeRing R
  module Mn (n : ℕ) where
    open CommutativeRing (Multi n) public
    open LR (Multi n) public using (coeff; _≈ₚ_; coeffs; at; ≈-refl; ≈-sym; ≈-trans; cons-cong; _+ₚ_; _*ₚ_; const; *-const)

-- Coefficients of a list under a map sending 0 to 0.
module _ {n : ℕ} where
  private module M = Mn n
  open IsRingHomomorphism (embed-hom n) using (0#-homo; 1#-homo; ⟦⟧-cong)

  coeff-map : ∀ (P : List Rg.Carrier) k → M._≈_ (M.coeff (map (embed n) P) k) (embed n (LR.coeff R P k))
  coeff-map [] k = M.sym 0#-homo
  coeff-map (a ∷ P) zero = M.refl
  coeff-map (a ∷ P) (suc k) = coeff-map P k

  Monic-lift : ∀ {d G} → MRB.Monic R d G → MRB.Monic (Multi n) d (map (embed n) G)
  Monic-lift {d} {G} (lt MRB., one) =
    (λ i le → M.trans (coeff-map G i) (M.trans (⟦⟧-cong (lt i le)) 0#-homo)) MRB.,
    M.trans (coeff-map G d) (M.trans (⟦⟧-cong one) 1#-homo)

  private
    module U = LR R
    module M′ = LR (Multi n)
    f = embed n
    open IsRingHomomorphism (embed-hom n) using (+-homo; *-homo)

  map-+ : ∀ p q → map f (p U.+ₚ q) M′.≈ₚ (map f p M′.+ₚ map f q)
  map-+ [] q = M′.≈-refl
  map-+ (a ∷ p) [] = M′.≈-refl
  map-+ (a ∷ p) (b ∷ q) = M′.cons-cong (+-homo a b) (map-+ p q)

  map-· : ∀ a q → map f (a U.· q) M′.≈ₚ (f a M′.· map f q)
  map-· a [] = M′.≈-refl
  map-· a (b ∷ q) = M′.cons-cong (*-homo a b) (map-· a q)

  map-* : ∀ p q → map f (p U.*ₚ q) M′.≈ₚ (map f p M′.*ₚ map f q)
  map-* [] q = M′.≈-refl
  map-* (a ∷ p) q = M′.≈-trans (map-+ (a U.· q) (Rg.0# ∷ p U.*ₚ q))
    (M′.+-cong {p = map f (a U.· q)} {q = map f (Rg.0# ∷ p U.*ₚ q)} (map-· a q) (M′.cons-cong 0#-homo (map-* p q)))

  pow-embed : ∀ G r → LT.pow (Multi n) (map f G) r M′.≈ₚ map f (LT.pow R G r)
  pow-embed G zero = M′.cons-cong (M.sym 1#-homo) M′.≈-refl
  pow-embed G (suc r) = M′.≈-trans (M′.*-congʳ (map f G) (pow-embed G r)) (M′.≈-sym (map-* G (LT.pow R G r)))

-- The univariate P as a polynomial in xᵢ.
liftAt : ∀ {n} → Fin n → List Rg.Carrier → Poly n
liftAt {suc n} fz P = map (embed n) P
liftAt {suc n} (fs i) P = liftAt i P ∷ []

module _ {d : ℕ} (G : List Rg.Carrier) (monicG : MRB.Monic R d G) (r : ℕ) where
  private
    outer : ∀ n → _
    outer n = PR.remainder (Multi n) (map (embed n) G) (Monic-lift monicG) r
    outerQ : ∀ n → _
    outerQ n = PR.quotient (Multi n) (map (embed n) G) (Monic-lift monicG) r

  reduceAt : ∀ {n} → Fin n → Poly n → Poly n
  reduceAt {suc n} fz F = outer n F
  reduceAt {suc n} (fs i) F = map (reduceAt i) F

  quotientAt : ∀ {n} → Fin n → Poly n → Poly n
  quotientAt {suc n} fz F = outerQ n F
  quotientAt {suc n} (fs i) F = map (quotientAt i) F

  -- Degree in xᵢ is below D.
  DegAt : ∀ {n} → Fin n → ℕ → Poly n → Set c
  DegAt {suc n} fz D F = Lift c (length F P.≡ D)
  DegAt {suc n} (fs i) D F = All (DegAt i D) F

  boundAt : ∀ {n} (i : Fin n) F → DegAt i (r ℕ.* d) (reduceAt i F)
  boundAt {suc n} fz F = lift (PR.power-bounded (Multi n) (map (embed n) G) (Monic-lift monicG) r F)
  boundAt {suc n} (fs i) F = all F
    where
    all : ∀ F → All (DegAt i (r ℕ.* d)) (map (reduceAt i) F)
    all [] = []
    all (x ∷ F) = boundAt i x ∷ all F

  idealAt : ∀ {n} (i : Fin n) F →
    CommutativeRing._≈_ (Multi n) F
      (CommutativeRing._+_ (Multi n) (CommutativeRing._*_ (Multi n) (quotientAt i F) (liftAt i (LT.pow R G r))) (reduceAt i F))
  idealAt {suc n} fz F = M.≈-trans (PR.power-ideal (Multi n) (map (embed n) G) (Monic-lift monicG) r F)
    (M.+-cong {p = outerQ n F M.*ₚ LT.pow (Multi n) (map (embed n) G) r} {q = outer n F} (M.*-congʳ (outerQ n F) (pow-map r)) M.≈-refl)
    where
    module M = LR (Multi n)
    pow-map : ∀ r → LT.pow (Multi n) (map (embed n) G) r M.≈ₚ map (embed n) (LT.pow R G r)
    pow-map = pow-embed G
  idealAt {suc n} (fs i) F = pointwise F
    where
    module M = LR (Multi n)
    module N = Mn n
    g = liftAt i (LT.pow R G r)
    pointwise : ∀ F → M._≈ₚ_ F ((map (quotientAt i) F M.*ₚ (g ∷ [])) M.+ₚ map (reduceAt i) F)
    pointwise F = M.≈-trans (go F) (M.+-cong (M.≈-sym (M.≈-trans (M.*-const (map (quotientAt i) F) g) (scale F))) M.≈-refl)
      where
      scale : ∀ F → M._≈ₚ_ (map (g N.*_) (map (quotientAt i) F)) (map (λ x → quotientAt i x N.* g) F)
      scale [] = M.≈-refl
      scale (x ∷ F) = M.cons-cong (N.*-comm g (quotientAt i x)) (scale F)
      go : ∀ F → M._≈ₚ_ F (map (λ x → quotientAt i x N.* g) F M.+ₚ map (reduceAt i) F)
      go [] = M.≈-refl
      go (x ∷ F) = M.cons-cong (idealAt i x) (go F)
