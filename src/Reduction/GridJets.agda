{-# OPTIONS --safe --without-K #-}
-- Reduction modulo G^r, G = Π_{a∈S}(X − a) a product of linear factors over a node list S,
-- preserves the Hasse jets of order < r at every node:
--   `jet-preserved`: for a ∈ S and k < r, coeff (taylor a F̄) k = coeff (taylor a F) k, F̄ = remainder F.
-- Reason: F − F̄ = Q·G^r and every jet of order < r of G^r at a node vanishes
-- (`Polynomial.MixedRadixBasis.mrb-jet-below`); jets of a product with such a factor vanish (`low-prod`).
open import Algebra.Bundles using (CommutativeRing)
module Reduction.GridJets {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; 0#; 1#; refl; sym; trans; +-identityˡ) renaming (+-cong to +ᴿ-cong)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.Any using (Any)
open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (pow; taylor; plus; compose-cong; compose-+; compose-*)
open import Polynomial.UnitNodeInterpolation R using (Bprod)
open import Polynomial.MixedRadixBasis R using (Monic; Monic-Bprod; Monic-one; Monic-cong; mrb-jet-below)
open import Polynomial.JetVanishing R using (low-prod)
open import Reduction.PowerRemainder R using (remainder; quotient; power-ideal)

-- G = Π_{a∈S}(X − a) is monic of degree |S|.
Bprod-monic : ∀ as → Monic (length as) (Bprod as)
Bprod-monic as = Monic-cong (*-identityˡ (Bprod as)) (Monic-Bprod Monic-one as)

module _ (as : List Carrier) (r : ℕ) where
  private
    G = Bprod as
    rem = remainder G (Bprod-monic as) r
    quo = quotient G (Bprod-monic as) r

  -- Jets of order < r of any multiple of G^r vanish at nodes.
  multiple-jet : ∀ a → Any (a ≈_) as → ∀ Q k → k < r → coeff (taylor a (Q *ₚ pow G r)) k ≈ 0#
  multiple-jet a a∈ Q k k<r =
    trans (at (compose-* Q (pow G r) (plus a)) k)
      (low-prod (taylor a Q) (taylor a (pow G r)) k λ j j≤k →
        trans (at (compose-cong (plus a) (≈-sym (*-identityˡ (pow G r)))) j)
              (mrb-jet-below as a a∈ r 0 j (NP.≤-<-trans j≤k k<r)))

  jet-preserved : ∀ a → Any (a ≈_) as → ∀ k → k < r → ∀ F → coeff (taylor a (rem F)) k ≈ coeff (taylor a F) k
  jet-preserved a a∈ k k<r F = sym
    (trans (at (compose-cong (plus a) (power-ideal G (Bprod-monic as) r F)) k)
    (trans (at (compose-+ (quo F *ₚ pow G r) (rem F) (plus a)) k)
    (trans (coeff-+ (taylor a (quo F *ₚ pow G r)) (taylor a (rem F)) k)
    (trans (+ᴿ-cong (multiple-jet a a∈ (quo F) k k<r) refl) (+-identityˡ _)))))
