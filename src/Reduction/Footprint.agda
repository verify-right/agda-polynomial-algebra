{-# OPTIONS --safe --without-K #-}
-- Footprint bridge. For grid divisors Gᵢ = Π_{a∈Sᵢ}(X − a) with multiplicities rᵢ and F of total degree < K,
-- the reduced F̄ = reduceAll F
--   * lies in the footprint: degree < rᵢ·|Sᵢ| in each xᵢ (`BoundAll`) and total degree < K (`TotLt`);
--   * differs from F by an element of I with explicit quotients;
--   * has the same Hasse jets as F of every order kᵢ < rᵢ at every grid point.
-- So questions about F (vanishing with multiplicity on the grid) reduce to footprint polynomials.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.Footprint {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base as V using (Vec)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Polynomial.Multivariate R using (Multi; Poly)
open import Reduction.AllVariables R
open import Reduction.TotalDegree R using (TotLt; reduceAll-tot)
open import Reduction.GridJetsAll R using (Grid; toDiv; Jet; Adm; jet-reduceAll)

private
  module Rg = CommutativeRing R
  module N (n : ℕ) = CommutativeRing (Multi n)

footprint : ∀ {n} (gs : Vec Grid n) {K} F → TotLt n K F →
  let Ds = V.map toDiv gs ; F̄ = reduceAll Ds F in
  BoundAll Ds F̄ × TotLt n K F̄
  × Σ (Fin n → Poly n) (λ Qs → N._≈_ n F (N._+_ n (combo Ds Qs) F̄))
  × (∀ p ks → Adm gs p ks → Jet p ks F̄ Rg.≈ Jet p ks F)
footprint gs F t =
  boundAll (V.map toDiv gs) F , reduceAll-tot (V.map toDiv gs) t ,
  (quotients (V.map toDiv gs) F , idealAll (V.map toDiv gs) F) ,
  (λ p ks adm → jet-reduceAll gs p ks adm F)
