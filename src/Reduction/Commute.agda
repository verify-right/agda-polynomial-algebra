{-# OPTIONS --safe --without-K #-}
-- Reductions in distinct variables commute.
--   `reduceAt-0`, `reduceAt-cong`, `reduceAt-+`, `reduceAt-embed`: reduction in one variable is additive and
--   commutes with multiplication by constants of R;
--   `commute`: for i ≠ j, reducing modulo G(xᵢ)^r and modulo G′(xⱼ)^r′ in either order gives the same result.
-- Key step (`outer-commute`): an additive map φ on coefficients that commutes with constants
-- commutes with the remainder in the outer variable, since that remainder is unique
-- (`Reduction.RemainderLaws`) and the divisor has constant coefficients.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.Commute {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_; map; length)
import Data.List.Properties as LP
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
import Level
import Reduction.LengthBound as LB
open import Polynomial.Multivariate R using (Multi; Poly; embed)
import Polynomial.ListRing as LR
import Polynomial.ListTaylor as LT
import Polynomial.UnitNodeVanishing as UV
import Polynomial.MixedRadixBasis as MRB
import Reduction.RemainderLaws as RL
import Reduction.PowerRemainder as PR
open import Reduction.Multivariate R using (reduceAt; Monic-lift; pow-embed)

private
  module Rg = CommutativeRing R
  module N (n : ℕ) = CommutativeRing (Multi n)

  -- An additive, constant-linear map on Multi n.
  record Linear (n : ℕ) (φ : Poly n → Poly n) : Set (c Level.⊔ ℓ) where
    field
      φ-0 : N._≈_ n (φ (N.0# n)) (N.0# n)
      φ-cong : ∀ {x y} → N._≈_ n x y → N._≈_ n (φ x) (φ y)
      φ-+ : ∀ x y → N._≈_ n (φ (N._+_ n x y)) (N._+_ n (φ x) (φ y))
      φ-e : ∀ a x → N._≈_ n (φ (N._*_ n (embed n a) x)) (N._*_ n (embed n a) (φ x))

  module OnLists {n : ℕ} {φ : Poly n → Poly n} (L : Linear n φ) where
    open Linear L
    module M = LR (Multi n)
    module K = N n

    coeff-map : ∀ xs k → K._≈_ (M.coeff (map φ xs) k) (φ (M.coeff xs k))
    coeff-map [] k = K.sym φ-0
    coeff-map (x ∷ xs) zero = K.refl
    coeff-map (x ∷ xs) (suc k) = coeff-map xs k

    map-resp : ∀ {xs ys} → xs M.≈ₚ ys → map φ xs M.≈ₚ map φ ys
    map-resp {xs} {ys} e = M.coeffs λ k → K.trans (coeff-map xs k) (K.trans (φ-cong (M.at e k)) (K.sym (coeff-map ys k)))

    map-add : ∀ xs ys → map φ (xs M.+ₚ ys) M.≈ₚ (map φ xs M.+ₚ map φ ys)
    map-add xs ys = M.coeffs λ k →
      K.trans (coeff-map (xs M.+ₚ ys) k)
      (K.trans (φ-cong (M.coeff-+ xs ys k))
      (K.trans (φ-+ _ _)
      (K.trans (K.+-cong (K.sym (coeff-map xs k)) (K.sym (coeff-map ys k)))
               (K.sym (M.coeff-+ (map φ xs) (map φ ys) k)))))

    -- φ(a · e(h)) = φ(a) · e(h) coefficientwise.
    map-scale : ∀ a (h : List Rg.Carrier) → map φ (a M.· map (embed n) h) M.≈ₚ (φ a M.· map (embed n) h)
    map-scale a [] = M.≈-refl
    map-scale a (x ∷ h) = M.cons-cong
      (K.trans (φ-cong (K.*-comm a (embed n x))) (K.trans (φ-e x a) (K.*-comm (embed n x) (φ a))))
      (map-scale a h)

    map-* : ∀ Q (h : List Rg.Carrier) → map φ (Q M.*ₚ map (embed n) h) M.≈ₚ (map φ Q M.*ₚ map (embed n) h)
    map-* [] h = M.≈-refl
    map-* (a ∷ Q) h = M.≈-trans (map-add (a M.· map (embed n) h) (K.0# ∷ Q M.*ₚ map (embed n) h))
      (M.+-cong {p = map φ (a M.· map (embed n) h)} (map-scale a h) (M.cons-cong φ-0 (map-* Q h)))

module _ {d : ℕ} (G : List Rg.Carrier) (monicG : MRB.Monic R d G) (r : ℕ) where
  private
    module Out (n : ℕ) where
      G′ = map (embed n) G
      m′ = Monic-lift {n} monicG
      rem : Poly (suc n) → Poly (suc n)
      rem = PR.remainder (Multi n) G′ m′ r
      quo : Poly (suc n) → Poly (suc n)
      quo = PR.quotient (Multi n) G′ m′ r
      module L = RL (Multi n)
      module M = LR (Multi n)
      cong = L.remainder-cong G′ m′ r
      add = L.remainder-+ G′ m′ r
      scl = L.remainder-· G′ m′ r
      idem = L.remainder-idem G′ m′ r
      kill = L.remainder-kill G′ m′ r

  -- The outer remainder commutes with any constant-linear φ applied to coefficients.
  outer-commute : ∀ {n} {φ : Poly n → Poly n} → Linear n φ → ∀ F →
    LR._≈ₚ_ (Multi n) (Out.rem n (map φ F)) (map φ (Out.rem n F))
  outer-commute {n} {φ} Lφ F =
    M.≈-trans (cong (OL.map-resp (PR.power-ideal (Multi n) G′ m′ r F)))
    (M.≈-trans (cong (OL.map-add (quo F M.*ₚ H) (rem F)))
    (M.≈-trans (add (map φ (quo F M.*ₚ H)) (map φ (rem F)))
    (M.≈-trans (M.+-cong {p = rem (map φ (quo F M.*ₚ H))} killed (idem ltφ))
               M.≈-refl)))
    where
    open Out n
    module OL = OnLists Lφ
    module K = N n
    H = LT.pow (Multi n) G′ r
    h = LT.pow R G r
    killed : rem (map φ (quo F M.*ₚ H)) M.≈ₚ []
    killed = M.≈-trans (cong (M.≈-trans (OL.map-resp (M.*-congʳ (quo F) (pow-embed G r)))
                               (M.≈-trans (OL.map-* (quo F) h) (M.*-congʳ (map φ (quo F)) (M.≈-sym (pow-embed G r))))))
                       (kill (map φ (quo F)))
    ltφ : UV.Lt (Multi n) (r ℕ.* d) (map φ (rem F))
    ltφ = P.subst (λ k → UV.Lt (Multi n) k (map φ (rem F)))
            (P.trans (LP.length-map φ (rem F)) (PR.power-bounded (Multi n) G′ m′ r F)) (LB.Lt-length (Multi n) (map φ (rem F)))

  -- Reduction in one variable is constant-linear.
  linear : ∀ {n} (i : Fin n) → Linear n (reduceAt G monicG r i)
  linear {suc n} fz = record
    { φ-0 = idem {[]} (λ _ _ → N.refl n)
    ; φ-cong = cong
    ; φ-+ = add
    ; φ-e = λ a x → M.≈-trans (cong (const-· (embed n a) x))
                     (M.≈-trans (scl (embed n a) x) (M.≈-sym (const-· (embed n a) (rem x)))) }
    where
    open Out n
    const-· : ∀ a p → (M.const a M.*ₚ p) M.≈ₚ (a M.· p)
    const-· a p = M.≈-trans (M.*-comm (M.const a) p) (M.*-const p a)
  linear {suc n} (fs i) = record
    { φ-0 = M.≈-refl
    ; φ-cong = OL.map-resp
    ; φ-+ = OL.map-add
    ; φ-e = λ a x → M.≈-trans (OL.map-resp (const-· (embed n a) x))
                     (M.≈-trans (sc a x) (M.≈-sym (const-· (embed n a) (map φ x)))) }
    where
    module M = LR (Multi n)
    φ = reduceAt G monicG r i
    Li = linear i
    module OL = OnLists Li
    open Linear Li
    const-· : ∀ a p → (M.const a M.*ₚ p) M.≈ₚ (a M.· p)
    const-· a p = M.≈-trans (M.*-comm (M.const a) p) (M.*-const p a)
    sc : ∀ a xs → map φ (embed n a M.· xs) M.≈ₚ (embed n a M.· map φ xs)
    sc a [] = M.≈-refl
    sc a (y ∷ xs) = M.cons-cong (φ-e a y) (sc a xs)

module _ {d d′ : ℕ} (G : List Rg.Carrier) (mG : MRB.Monic R d G) (r : ℕ)
                    (G′ : List Rg.Carrier) (mG′ : MRB.Monic R d′ G′) (r′ : ℕ) where
  commute : ∀ {n} (i j : Fin n) → ¬ i P.≡ j → ∀ F →
    N._≈_ n (reduceAt G mG r i (reduceAt G′ mG′ r′ j F)) (reduceAt G′ mG′ r′ j (reduceAt G mG r i F))
  commute {suc n} fz fz ne F with () ← ne P.refl
  commute {suc n} fz (fs j) ne F = outer-commute G mG r (linear G′ mG′ r′ j) F
  commute {suc n} (fs i) fz ne F = LR.≈-sym (Multi n) (outer-commute G′ mG′ r′ (linear G mG r i) F)
  commute {suc n} (fs i) (fs j) ne F = go F
    where
    go : ∀ F → LR._≈ₚ_ (Multi n) (map (reduceAt G mG r i) (map (reduceAt G′ mG′ r′ j) F))
                                  (map (reduceAt G′ mG′ r′ j) (map (reduceAt G mG r i) F))
    go [] = LR.≈-refl (Multi n)
    go (x ∷ F) = LR.cons-cong (Multi n) (commute i j (λ e → ne (P.cong fs e)) x) (go F)
