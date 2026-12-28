{-# OPTIONS --safe --without-K #-}
-- Laws of `Reduction.AllVariables.reduceAll`, lifted from `Reduction.RemainderLaws` one variable at a time:
--   `reduceAll-cong`, `reduceAll-0`, `reduceAll-+`: reduction respects ≈ and is additive;
--   `reduceAll-kill`: it sends every Q·Gᵢ(xᵢ)^rᵢ to 0, hence every element of I (`reduceAll-combo`);
--   `reduceAll-idem`: it fixes every polynomial of degree < rᵢ·dᵢ in each xᵢ;
--   `reduceAll-unique`: if F = Σᵢ Qᵢ·Gᵢ(xᵢ)^rᵢ + F′ with F′ bounded in every variable, then F′ = reduceAll F.
-- The quotients Qᵢ themselves are not unique once n ≥ 2: Gⱼ^rⱼ·(Gᵢ^rᵢ) − Gᵢ^rᵢ·(Gⱼ^rⱼ) = 0.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.AllVariablesLaws {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
import Relation.Binary.PropositionalEquality as P
import Reduction.LengthBound as LB
open import Polynomial.Multivariate R using (Multi; Poly; embed)
import Polynomial.ListRing as LR
import Polynomial.UnitNodeVanishing as UV
import Reduction.RemainderLaws as RL
open import Reduction.Multivariate R using (liftAt; reduceAt; quotientAt; idealAt; Monic-lift; pow-embed)
open import Reduction.AllVariables R

private
  module N (n : ℕ) = CommutativeRing (Multi n)

  -- Lists over Multi n under maps f with f 0 ≈ 0.
  module Lists {n : ℕ} where
    module M = LR (Multi n)
    module K = N n

    coeff-map : ∀ (f : Poly n → Poly n) → K._≈_ (f K.0#) K.0# → ∀ xs k → K._≈_ (M.coeff (map f xs) k) (f (M.coeff xs k))
    coeff-map f f0 [] k = K.sym f0
    coeff-map f f0 (x ∷ xs) zero = K.refl
    coeff-map f f0 (x ∷ xs) (suc k) = coeff-map f f0 xs k

    map-resp : ∀ (f : Poly n → Poly n) → K._≈_ (f K.0#) K.0# → (∀ {x y} → K._≈_ x y → K._≈_ (f x) (f y)) →
      ∀ {xs ys} → xs M.≈ₚ ys → map f xs M.≈ₚ map f ys
    map-resp f f0 fc {xs} {ys} e = M.coeffs λ k →
      K.trans (coeff-map f f0 xs k) (K.trans (fc (M.at e k)) (K.sym (coeff-map f f0 ys k)))

    map-add : ∀ (f : Poly n → Poly n) → K._≈_ (f K.0#) K.0# → (∀ {x y} → K._≈_ x y → K._≈_ (f x) (f y)) →
      (∀ x y → K._≈_ (f (K._+_ x y)) (K._+_ (f x) (f y))) →
      ∀ xs ys → map f (xs M.+ₚ ys) M.≈ₚ (map f xs M.+ₚ map f ys)
    map-add f f0 fc fa xs ys = M.coeffs λ k →
      K.trans (coeff-map f f0 (xs M.+ₚ ys) k)
      (K.trans (fc (M.coeff-+ xs ys k))
      (K.trans (fa _ _)
      (K.trans (K.+-cong (K.sym (coeff-map f f0 xs k)) (K.sym (coeff-map f f0 ys k)))
               (K.sym (M.coeff-+ (map f xs) (map f ys) k)))))

    zeros : ∀ {xs : List (Poly n)} → All (λ x → K._≈_ x K.0#) xs → xs M.≈ₚ []
    zeros [] = M.≈-refl
    zeros {x ∷ xs} (z ∷ zs) = M.coeffs λ { zero → z ; (suc k) → M.at (zeros zs) k }

    fixed : ∀ (f : Poly n → Poly n) {P : Poly n → Set c} → (∀ {x} → P x → K._≈_ (f x) x) →
      ∀ {xs} → All P xs → map f xs M.≈ₚ xs
    fixed f fx [] = M.≈-refl
    fixed f fx (p ∷ ps) = M.cons-cong (fx p) (fixed f fx ps)

  module RLn {n : ℕ} (D : Divisor) where
    private
      module L = RL (Multi n)
      G′ = map (embed n) (Divisor.G D)
      m′ = Monic-lift {n} (Divisor.monic D)
    remainder-cong = L.remainder-cong G′ m′ (Divisor.r D)
    remainder-+ = L.remainder-+ G′ m′ (Divisor.r D)
    remainder-· = L.remainder-· G′ m′ (Divisor.r D)
    remainder-idem = L.remainder-idem G′ m′ (Divisor.r D)
    remainder-kill = L.remainder-kill G′ m′ (Divisor.r D)

reduceAll-0 : ∀ {n} (Ds : Vec Divisor n) → N._≈_ n (reduceAll Ds (N.0# n)) (N.0# n)
reduceAll-cong : ∀ {n} (Ds : Vec Divisor n) {F F′} → N._≈_ n F F′ → N._≈_ n (reduceAll Ds F) (reduceAll Ds F′)

reduceAll-0 [] = N.refl 0
reduceAll-0 {suc n} (D ∷ Ds) =
  Lists.map-resp {n} (reduceAll Ds) (reduceAll-0 Ds) (reduceAll-cong Ds)
    (RLn.remainder-idem {n} D {[]} (λ i _ → N.refl n))

reduceAll-cong [] e = e
reduceAll-cong {suc n} (D ∷ Ds) e =
  Lists.map-resp {n} (reduceAll Ds) (reduceAll-0 Ds) (reduceAll-cong Ds) (RLn.remainder-cong {n} D e)

reduceAll-+ : ∀ {n} (Ds : Vec Divisor n) F F′ →
  N._≈_ n (reduceAll Ds (N._+_ n F F′)) (N._+_ n (reduceAll Ds F) (reduceAll Ds F′))
reduceAll-+ [] F F′ = N.refl 0
reduceAll-+ {suc n} (D ∷ Ds) F F′ =
  M.≈-trans (Lists.map-resp {n} (reduceAll Ds) (reduceAll-0 Ds) (reduceAll-cong Ds) (RLn.remainder-+ {n} D F F′))
    (Lists.map-add {n} (reduceAll Ds) (reduceAll-0 Ds) (reduceAll-cong Ds) (reduceAll-+ Ds) (red F) (red F′))
  where
  module M = LR (Multi n)
  red = reduceAt (Divisor.G D) (Divisor.monic D) (Divisor.r D) {suc n} fz

reduceAll-kill : ∀ {n} (Ds : Vec Divisor n) (i : Fin n) Q →
  N._≈_ n (reduceAll Ds (N._*_ n Q (liftAt i (Divisor.power (lookup Ds i))))) (N.0# n)
reduceAll-kill {suc n} (D ∷ Ds) fz Q =
  Lists.map-resp {n} (reduceAll Ds) (reduceAll-0 Ds) (reduceAll-cong Ds)
    (M.≈-trans (RLn.remainder-cong {n} D (M.*-congʳ Q (M.≈-sym (pow-embed (Divisor.G D) (Divisor.r D)))))
               (RLn.remainder-kill {n} D Q))
  where module M = LR (Multi n)
reduceAll-kill {suc n} (D ∷ Ds) (fs j) Q =
  M.≈-trans (Lists.map-resp {n} (reduceAll Ds) (reduceAll-0 Ds) (reduceAll-cong Ds)
              (M.≈-trans (RLn.remainder-cong {n} D (M.*-const Q g)) (RLn.remainder-· {n} D g Q)))
            (Lists.zeros {n} (all (reduceAt (Divisor.G D) (Divisor.monic D) (Divisor.r D) {suc n} fz Q)))
  where
  module M = LR (Multi n)
  g = liftAt j (Divisor.power (lookup Ds j))
  all : ∀ xs → All (λ x → N._≈_ n x (N.0# n)) (map (reduceAll Ds) (g M.· xs))
  all [] = []
  all (x ∷ xs) = N.trans n (reduceAll-cong Ds (N.*-comm n g x)) (reduceAll-kill Ds j x) ∷ all xs

-- Every element Σᵢ Qᵢ·Gᵢ(xᵢ)^rᵢ of I reduces to 0.
reduceAll-combo : ∀ {n} (Ds : Vec Divisor n) Qs → N._≈_ n (reduceAll Ds (combo Ds Qs)) (N.0# n)
reduceAll-combo {n} Ds Qs = sum (λ j → N._*_ n (Qs j) (liftAt j (Divisor.power (lookup Ds j)))) (λ j → reduceAll-kill Ds j (Qs j))
  where
  sum : ∀ {k} (f : Fin k → Poly n) → (∀ j → N._≈_ n (reduceAll Ds (f j)) (N.0# n)) →
        N._≈_ n (reduceAll Ds (sumF {n} f)) (N.0# n)
  sum {zero} f z = reduceAll-0 Ds
  sum {suc k} f z = N.trans n (reduceAll-+ Ds (f fz) (sumF {n} (λ j → f (fs j))))
    (N.trans n (N.+-cong n (z fz) (sum (λ j → f (fs j)) (λ j → z (fs j)))) (N.+-identityˡ n (N.0# n)))

reduceAll-idem : ∀ {n} (Ds : Vec Divisor n) {F} → BoundAll Ds F → N._≈_ n (reduceAll Ds F) F
reduceAll-idem [] _ = N.refl 0
reduceAll-idem {suc n} (D ∷ Ds) {F} (len , bs) =
  M.≈-trans (Lists.map-resp {n} (reduceAll Ds) (reduceAll-0 Ds) (reduceAll-cong Ds)
              (RLn.remainder-idem {n} D (P.subst (λ k → UV.Lt (Multi n) k F) len (LB.Lt-length (Multi n) F))))
            (Lists.fixed {n} (reduceAll Ds) (reduceAll-idem Ds) bs)
  where module M = LR (Multi n)

reduceAll-unique : ∀ {n} (Ds : Vec Divisor n) {F F′} Qs →
  N._≈_ n F (N._+_ n (combo Ds Qs) F′) → BoundAll Ds F′ → N._≈_ n (reduceAll Ds F) F′
reduceAll-unique {n} Ds {F} {F′} Qs e b =
  N.trans n (reduceAll-cong Ds e)
  (N.trans n (reduceAll-+ Ds (combo Ds Qs) F′)
  (N.trans n (N.+-cong n (reduceAll-combo Ds Qs) (reduceAll-idem Ds b)) (N.+-identityˡ n F′)))

-- Reducing first in any one variable xᵢ does not change the canonical form.
reduceAll-reduceAt : ∀ {n} (Ds : Vec Divisor n) (i : Fin n) F →
  let D = lookup Ds i in
  N._≈_ n (reduceAll Ds (reduceAt (Divisor.G D) (Divisor.monic D) (Divisor.r D) i F)) (reduceAll Ds F)
reduceAll-reduceAt {n} Ds i F =
  N.sym n (N.trans n (reduceAll-cong Ds (idealAt (Divisor.G D) (Divisor.monic D) (Divisor.r D) i F))
    (N.trans n (reduceAll-+ Ds _ _)
    (N.trans n (N.+-cong n (reduceAll-kill Ds i (quotientAt (Divisor.G D) (Divisor.monic D) (Divisor.r D) i F)) (N.refl n))
      (N.+-identityˡ n _))))
  where D = lookup Ds i
