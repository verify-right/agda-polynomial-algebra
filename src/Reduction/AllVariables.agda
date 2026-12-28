{-# OPTIONS --safe --without-K #-}
-- Reduction of F ∈ R[x₀,…,x_{n−1}] modulo the ideal I = (G₀(x₀)^r₀, …, G_{n−1}(x_{n−1})^r_{n−1}),
-- each Gᵢ ∈ R[X] monic of degree dᵢ.
--   * `reduceAll Ds F`: reduce in x₀ (`Reduction.Multivariate.reduceAt`), then reduce every
--     coefficient in the remaining variables;
--   * `boundAll`: the result has degree < rᵢ·dᵢ in every xᵢ;
--   * `idealAll`: F = Σᵢ Qᵢ·Gᵢ(xᵢ)^rᵢ + reduceAll Ds F, with explicit quotients `quotients Ds F i`.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.AllVariables {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.List.Base as L using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Polymorphic.Base using (⊤)
import Relation.Binary.PropositionalEquality as P
import Level
import Data.List.Properties as LP
open import Polynomial.Multivariate R using (Multi; Poly)
import Polynomial.ListRing as LR
import Polynomial.ListTaylor as LT
import Polynomial.MixedRadixBasis as MRB
open import Reduction.Multivariate R using (reduceAt; quotientAt; boundAt; idealAt; liftAt)

private module Rg = CommutativeRing R

-- A divisor Gᵢ^rᵢ for one variable.
record Divisor : Set (c Level.⊔ ℓ) where
  constructor divisor
  field
    {d} : ℕ
    G : List Rg.Carrier
    monic : MRB.Monic R d G
    r : ℕ
  power : List Rg.Carrier
  power = LT.pow R G r
open Divisor

private
  module N (n : ℕ) = CommutativeRing (Multi n)

  red₀ : ∀ {n} → Divisor → Poly (suc n) → Poly (suc n)
  red₀ {n} D = reduceAt (G D) (monic D) (r D) {suc n} fz

  quo₀ : ∀ {n} → Divisor → Poly (suc n) → Poly (suc n)
  quo₀ {n} D = quotientAt (G D) (monic D) (r D) {suc n} fz

-- Sum over Fin k in Multi n.
sumF : ∀ {n k} → (Fin k → Poly n) → Poly n
sumF {n} {zero} f = N.0# n
sumF {n} {suc k} f = N._+_ n (f fz) (sumF {n} (λ j → f (fs j)))

reduceAll : ∀ {n} → Vec Divisor n → Poly n → Poly n
reduceAll [] F = F
reduceAll {suc n} (D ∷ Ds) F = map (reduceAll Ds) (red₀ {n} D F)

quotients : ∀ {n} → Vec Divisor n → Poly n → Fin n → Poly n
quotients {suc n} (D ∷ Ds) F fz = quo₀ {n} D F
quotients {suc n} (D ∷ Ds) F (fs j) = map (λ c → quotients Ds c j) (red₀ {n} D F)

-- Σᵢ Qᵢ · Gᵢ(xᵢ)^rᵢ
combo : ∀ {n} → Vec Divisor n → (Fin n → Poly n) → Poly n
combo {n} Ds Qs = sumF {n} (λ j → N._*_ n (Qs j) (liftAt j (power (lookup Ds j))))

-- Degree < rᵢ·dᵢ in every variable.
BoundAll : ∀ {n} → Vec Divisor n → Poly n → Set c
BoundAll [] F = ⊤
BoundAll {suc n} (D ∷ Ds) F = (length F P.≡ r D ℕ.* d D) × All (BoundAll Ds) F

boundAll : ∀ {n} (Ds : Vec Divisor n) F → BoundAll Ds (reduceAll Ds F)
boundAll [] F = _
boundAll {suc n} (D ∷ Ds) F =
  P.trans (LP.length-map (reduceAll Ds) (red₀ {n} D F)) (Level.lower (boundAt (G D) (monic D) (r D) {suc n} fz F)) ,
  all (red₀ {n} D F)
  where
  all : ∀ xs → All (BoundAll Ds) (map (reduceAll Ds) xs)
  all [] = []
  all (x ∷ xs) = boundAll Ds x ∷ all xs

-- Coefficientwise sums and scalings in Multi (suc n).
private
  module _ {n : ℕ} where
    module M = LR (Multi n)
    module K = N n

    map-zero : ∀ (xs : List (Poly n)) → [] M.≈ₚ map (λ _ → K.0#) xs
    map-zero xs = M.coeffs (go xs)
      where
      go : ∀ xs k → K._≈_ (M.coeff [] k) (M.coeff (map (λ _ → K.0#) xs) k)
      go [] k = K.refl
      go (x ∷ xs) zero = K.refl
      go (x ∷ xs) (suc k) = go xs k

    map-+ : ∀ (f g : Poly n → Poly n) xs → (map f xs M.+ₚ map g xs) M.≈ₚ map (λ x → K._+_ (f x) (g x)) xs
    map-+ f g [] = M.≈-refl
    map-+ f g (x ∷ xs) = M.cons-cong K.refl (map-+ f g xs)

    map-scale : ∀ (f : Poly n → Poly n) a xs → (map f xs M.*ₚ M.const a) M.≈ₚ map (λ x → K._*_ (f x) a) xs
    map-scale f a xs = M.≈-trans (M.*-const (map f xs) a) (go xs)
      where
      go : ∀ xs → (a M.· map f xs) M.≈ₚ map (λ x → K._*_ (f x) a) xs
      go [] = M.≈-refl
      go (x ∷ xs) = M.cons-cong (K.*-comm a (f x)) (go xs)

    map-cong : ∀ {f g : Poly n → Poly n} → (∀ x → K._≈_ (f x) (g x)) → ∀ xs → map f xs M.≈ₚ map g xs
    map-cong e [] = M.≈-refl
    map-cong e (x ∷ xs) = M.cons-cong (e x) (map-cong e xs)

    map-id : ∀ xs → xs M.≈ₚ map (λ x → x) xs
    map-id [] = M.≈-refl
    map-id (x ∷ xs) = M.cons-cong K.refl (map-id xs)

    -- Σⱼ (hⱼ(xs) · const gⱼ) = map (λ x → Σⱼ hⱼ(x)·gⱼ) xs
    sum-map : ∀ {k} (h : Fin k → Poly n → Poly n) (g : Fin k → Poly n) xs →
      sumF {suc n} (λ j → map (h j) xs M.*ₚ M.const (g j)) M.≈ₚ map (λ x → sumF {n} (λ j → K._*_ (h j x) (g j))) xs
    sum-map {zero} h g xs = map-zero xs
    sum-map {suc k} h g xs =
      M.≈-trans (M.+-cong {p = map (h fz) xs M.*ₚ M.const (g fz)} (map-scale (h fz) (g fz) xs)
                          (sum-map (λ j → h (fs j)) (λ j → g (fs j)) xs))
                (map-+ (λ x → K._*_ (h fz x) (g fz)) (λ x → sumF {n} (λ j → K._*_ (h (fs j) x) (g (fs j)))) xs)

idealAll : ∀ {n} (Ds : Vec Divisor n) F → N._≈_ n F (N._+_ n (combo Ds (quotients Ds F)) (reduceAll Ds F))
idealAll [] F = Rg.sym (Rg.+-identityˡ F)
idealAll {suc n} (D ∷ Ds) F =
  W.≈-trans (idealAt (G D) (monic D) (r D) {suc n} fz F)
  (W.≈-trans (W.+-cong {p = Q₀L₀} W.≈-refl
     (W.≈-trans (W.≈-trans (map-id {n} Rd) (map-cong {n} (λ c → idealAll Ds c) Rd))
     (W.≈-trans (W.≈-sym (map-+ {n} (λ c → combo Ds (quotients Ds c)) (reduceAll Ds) Rd))
                (W.+-cong {q = map (reduceAll Ds) Rd} (W.≈-sym (sum-map {n} h g Rd)) W.≈-refl))))
  (W.≈-sym (W.+-assoc Q₀L₀ (sumF {suc n} (λ j → map (h j) Rd W.*ₚ W.const (g j))) (map (reduceAll Ds) Rd))))
  where
  module W = LR (Multi n)
  Rd : Poly (suc n)
  Rd = red₀ {n} D F
  Q₀L₀ : Poly (suc n)
  Q₀L₀ = quo₀ {n} D F W.*ₚ liftAt {suc n} fz (power D)
  h : Fin n → Poly n → Poly n
  h j c = quotients Ds c j
  g : Fin n → Poly n
  g j = liftAt j (power (lookup Ds j))
