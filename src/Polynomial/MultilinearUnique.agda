{-# OPTIONS --safe --without-K #-}
-- The multilinear extension is the only multilinear function with a given table of values on {0,1}ⁿ.
--
-- A function F : Rⁿ → R is multilinear (`Multilinear`) if in each variable it is the line through its values at 0 and 1:
--     F(r, rs) = (1 − r)·F(0, rs) + r·F(1, rs),  and F(r, ·) is multilinear for every r.
--   * `mle-multilinear`: existence: MLE(w) is multilinear (its values at {0,1}ⁿ are w by `Polynomial.Multilinear.mle-vertex`);
--   * `mle-unique`: a multilinear F is MLE of its own table, F(r) = MLE(b ↦ F(b))(r);
--   * `multilinear-ext`: two multilinear functions that agree on {0,1}ⁿ are equal.
-- So an identity between multilinear functions needs to be checked only at the 2ⁿ Boolean points.
-- These are instances of `Shape.Separate`: in one variable, a line is determined by its values at 0 and 1.
-- F need not respect the equality of R: only its values at (r, rs), (0, rs) and (1, rs) are compared.
-- Reference: Thaler, *Proofs, Arguments, and Zero-Knowledge*, §3.5 (existence and uniqueness of the multilinear
-- extension), https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MultilinearUnique {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Vec.Base using (Vec; _∷_)
import Algebra.Properties.Ring ring as RingP
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:+_; _:*_; _:=_)
open import Polynomial.Multilinear R using (Table; mle; mle-vertex; embed)
open import Shape.Separate using (module Separate)

-- The line through g 0 and g 1.
line : (Bool → Carrier) → Carrier → Carrier
line g r = (1# - r) * g false + r * g true

private
  line-η : ∀ g b → line g (if b then 1# else 0#) ≈ g b
  line-η g false = trans (+-cong (trans (*-congʳ (trans (+-congˡ RingP.-0#≈0#) (+-identityʳ 1#))) (*-identityˡ _)) (zeroˡ _)) (+-identityʳ _)
  line-η g true = trans (+-cong (trans (*-congʳ (-‿inverseʳ 1#)) (zeroˡ _)) (*-identityˡ _)) (+-identityˡ _)

  line-exchange : ∀ (w : Bool → Bool → Carrier) r s → line (λ a → line (w a) s) r ≈ line (λ b → line (λ a → w a b) r) s
  line-exchange w r s = solve 8 (λ u r t s a b c d → u :* (t :* a :+ s :* b) :+ r :* (t :* c :+ s :* d) :=
                                                     t :* (u :* a :+ r :* c) :+ s :* (u :* b :+ r :* d)) refl (1# - r) r (1# - s) s _ _ _ _

open Separate isEquivalence (λ b → if b then 1# else 0#) line (λ e _ → +-cong (*-congˡ (e false)) (*-congˡ (e true)))
open Generators line-η using (module Exchange)
open Exchange line-exchange using (lift-separate)

-- F(r, rs) = (1 − r)·F(0, rs) + r·F(1, rs), and F(r, ·) is multilinear.
Multilinear : ∀ {n} → (Vec Carrier n → Carrier) → Set _
Multilinear = Separately

multilinear-ext : ∀ {n} {F G : Vec Carrier n → Carrier} → Multilinear F → Multilinear G →
  (∀ b → F (embed b) ≈ G (embed b)) → ∀ rs → F rs ≈ G rs
multilinear-ext = separate-agree

-- Existence and uniqueness.
mle-multilinear : ∀ {n} (w : Table n) → Multilinear (mle w)
mle-multilinear {zero} w = tt
mle-multilinear {suc n} w = lift-separate (λ a → mle-multilinear (λ b → w (a ∷ b)))

mle-unique : ∀ {n} {F : Vec Carrier n → Carrier} → Multilinear F → ∀ rs → F rs ≈ mle (λ b → F (embed b)) rs
mle-unique mF = multilinear-ext mF (mle-multilinear _) (λ b → sym (mle-vertex _ b))

-- Linear combinations of multilinear functions are multilinear.
combine : ∀ {n} s t {F G : Vec Carrier n → Carrier} → Multilinear F → Multilinear G → Multilinear (λ rs → s * F rs + t * G rs)
combine s t {F} {G} f g = separate-op (λ h → s * h false + t * h true) (λ e → +-cong (*-congˡ (e false)) (*-congˡ (e true)))
  (λ w r → solve 8 (λ s t u r a b c d → s :* (u :* a :+ r :* b) :+ t :* (u :* c :+ r :* d) :=
                                        u :* (s :* a :+ t :* c) :+ r :* (s :* b :+ t :* d)) refl s t (1# - r) r _ _ _ _)
  {F = λ b → if b then G else F} (λ { false → f ; true → g })
