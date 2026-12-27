{-# OPTIONS --safe --without-K #-}
-- A solver for an arbitrary commutative semiring R, with natural-number
-- coefficients. The canonical map ℕ → R preserves + and ·, and equality
-- of naturals is decidable, so the standard library's solver
-- `Algebra.Solver.Ring` normalizes coefficients by computation. Negation
-- is the identity, as in `fromCommutativeSemiring`; expressions must not
-- use it. The commutative-ring counterpart is `Ring.IntegerSolver`.
open import Algebra.Bundles using (CommutativeSemiring; RawRing)
module Ring.NaturalSolver {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Function.Base using (id)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-homo-+; ×1-homo-*)
open import Algebra.Solver.Ring.AlmostCommutativeRing
  using (fromCommutativeSemiring; _-Raw-AlmostCommutative⟶_)

-- n · 1, with 0 ↦ 0# and 1 ↦ 1# definitionally.
nat : ℕ → Carrier
nat zero = 0#
nat (suc zero) = 1#
nat (suc (suc n)) = 1# + nat (suc n)

private
  nat-mult : ∀ n → nat n ≈ n × 1#
  nat-mult zero = refl
  nat-mult (suc zero) = sym (+-identityʳ 1#)
  nat-mult (suc (suc n)) = +-cong refl (nat-mult (suc n))

  transfer₂ : ∀ {f : ℕ → ℕ → ℕ} {g : Carrier → Carrier → Carrier} →
    (∀ {a b c d} → a ≈ b → c ≈ d → g a c ≈ g b d) →
    (∀ m n → f m n × 1# ≈ g (m × 1#) (n × 1#)) → ∀ m n → nat (f m n) ≈ g (nat m) (nat n)
  transfer₂ {f} cong h m n = trans (nat-mult (f m n)) (trans (h m n) (sym (cong (nat-mult m) (nat-mult n))))

nat-+ : ∀ m n → nat (m ℕ.+ n) ≈ nat m + nat n
nat-+ = transfer₂ {f = ℕ._+_} +-cong (×-homo-+ 1#)

nat-* : ∀ m n → nat (m ℕ.* n) ≈ nat m * nat n
nat-* = transfer₂ {f = ℕ._*_} *-cong ×1-homo-*

-- ℕ as a raw ring whose negation is the identity.
ℕ-raw : RawRing _ _
ℕ-raw = record
  { Carrier = ℕ ; _≈_ = E._≡_ ; _+_ = ℕ._+_ ; _*_ = ℕ._*_ ; -_ = id ; 0# = 0 ; 1# = 1 }

almost = fromCommutativeSemiring R

morphism : ℕ-raw -Raw-AlmostCommutative⟶ almost
morphism = record
  { ⟦_⟧ = nat ; +-homo = nat-+ ; *-homo = nat-* ; -‿homo = λ _ → refl
  ; 0-homo = refl ; 1-homo = refl }

private
  coefficient-equal : ∀ m n → Maybe (nat m ≈ nat n)
  coefficient-equal m n with m ℕP.≟ n
  ... | yes E.refl = just refl
  ... | no _ = nothing

open import Algebra.Solver.Ring ℕ-raw almost morphism coefficient-equal public
