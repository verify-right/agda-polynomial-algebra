{-# OPTIONS --safe --cubical-compatible #-}
-- The multilinear extension is the only multilinear function with a given table of values on {0,1}ⁿ.
--
-- A function F : Rⁿ → R is multilinear (`Multilinear`) if in each variable it is the line through its values at 0 and 1:
--     F(r, rs) = (1 − r)·F(0, rs) + r·F(1, rs),  and F(r, ·) is multilinear for every r.
--   * `mle-multilinear`: existence: MLE(w) is multilinear (its values at {0,1}ⁿ are w by `Polynomial.Multilinear.mle-vertex`);
--   * `mle-unique`: a multilinear F is MLE of its own table, F(r) = MLE(b ↦ F(b))(r);
--   * `multilinear-ext`: two multilinear functions that agree on {0,1}ⁿ are equal.
-- So an identity between multilinear functions needs to be checked only at the 2ⁿ Boolean points.
-- F need not respect the equality of R: only its values at (r, rs), (0, rs) and (1, rs) are compared.
-- Reference: Thaler, *Proofs, Arguments, and Zero-Knowledge*, §3.5 (existence and uniqueness of the multilinear
-- extension), https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MultilinearUnique {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Bool.Base using (true; false)
import Level
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_)
import Algebra.Properties.Ring ring as RingP
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:+_; _:*_; _:=_)
open import Polynomial.Multilinear R using (Table; mle; mle-cong; embed)

Multilinear : ∀ {n} → (Vec Carrier n → Carrier) → Set (c Level.⊔ ℓ)
Multilinear {zero} F = ⊤
Multilinear {suc n} F =
  (∀ r rs → F (r ∷ rs) ≈ (1# - r) * F (0# ∷ rs) + r * F (1# ∷ rs)) × (∀ r → Multilinear (λ rs → F (r ∷ rs)))

-- Uniqueness.
mle-unique : ∀ {n} {F : Vec Carrier n → Carrier} → Multilinear F → ∀ rs → F rs ≈ mle (λ b → F (embed b)) rs
mle-unique _ [] = refl
mle-unique (line , rest) (r ∷ rs) =
  trans (line r rs) (+-cong (*-congˡ (mle-unique (rest 0#) rs)) (*-congˡ (mle-unique (rest 1#) rs)))

multilinear-ext : ∀ {n} {F G : Vec Carrier n → Carrier} → Multilinear F → Multilinear G →
  (∀ b → F (embed b) ≈ G (embed b)) → ∀ rs → F rs ≈ G rs
multilinear-ext mF mG e rs = trans (mle-unique mF rs) (trans (mle-cong e rs) (sym (mle-unique mG rs)))

-- Linear combinations of multilinear functions are multilinear.
combine : ∀ {n} s t {F G : Vec Carrier n → Carrier} → Multilinear F → Multilinear G → Multilinear (λ rs → s * F rs + t * G rs)
combine {zero} s t _ _ = tt
combine {suc n} s t (f , f′) (g , g′) =
  (λ r rs → trans (+-cong (*-congˡ (f r rs)) (*-congˡ (g r rs)))
    (solve 8 (λ s t u r a b c d → s :* (u :* a :+ r :* b) :+ t :* (u :* c :+ r :* d) :=
                                  u :* (s :* a :+ t :* c) :+ r :* (s :* b :+ t :* d)) refl s t (1# - r) r _ _ _ _)) ,
  (λ r → combine s t (f′ r) (g′ r))

-- Existence.
mle-multilinear : ∀ {n} (w : Table n) → Multilinear (mle w)
mle-multilinear {zero} w = tt
mle-multilinear {suc n} w =
  (λ r rs → sym (+-cong (*-congˡ (at-0 _ _)) (*-congˡ (at-1 _ _)))) ,
  (λ r → combine (1# - r) r (mle-multilinear (λ b → w (false ∷ b))) (mle-multilinear (λ b → w (true ∷ b))))
  where
  at-0 : ∀ x y → (1# - 0#) * x + 0# * y ≈ x
  at-0 x y = trans (+-cong (trans (*-congʳ (trans (+-congˡ RingP.-0#≈0#) (+-identityʳ 1#))) (*-identityˡ x)) (zeroˡ y)) (+-identityʳ x)
  at-1 : ∀ x y → (1# - 1#) * x + 1# * y ≈ y
  at-1 x y = trans (+-cong (trans (*-congʳ (-‿inverseʳ 1#)) (zeroˡ x)) (*-identityˡ y)) (+-identityˡ y)
