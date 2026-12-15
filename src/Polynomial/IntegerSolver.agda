{-# OPTIONS --safe --without-K #-}

-- A ring solver for an arbitrary commutative ring R, with integer
-- coefficients. The canonical map ℤ → R is a ring homomorphism; integer
-- equality is decidable, so the standard library's solver
-- `Algebra.Solver.Ring` normalizes coefficients by computation. No
-- decidable equality on R is needed. Identities proved this way hold in
-- every commutative ring, of any characteristic.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.IntegerSolver {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _⊖_)
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-homo-+; ×1-homo-*)
import Algebra.Properties.AbelianGroup +-abelianGroup as Group
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -‿distribʳ-*)
open import Algebra.Solver.Ring.AlmostCommutativeRing
  using (fromCommutativeRing; _-Raw-AlmostCommutative⟶_)

-- n · 1, with 0 ↦ 0# and 1 ↦ 1# definitionally, so that solver
-- constants 0 and 1 match the ring's own constants.
nat : ℕ → Carrier
nat zero = 0#
nat (suc zero) = 1#
nat (suc (suc n)) = 1# + nat (suc n)

-- The canonical ring homomorphism ℤ → R.
int : ℤ → Carrier
int (+ n) = nat n
int -[1+ n ] = - nat (suc n)

private
  mult : ℕ → Carrier
  mult n = n × 1#

  int′ : ℤ → Carrier
  int′ (+ n) = mult n
  int′ -[1+ n ] = - mult (suc n)

  nat-mult : ∀ n → nat n ≈ mult n
  nat-mult zero = refl
  nat-mult (suc zero) = sym (+-identityʳ 1#)
  nat-mult (suc (suc n)) = +-cong refl (nat-mult (suc n))

  int-int′ : ∀ i → int i ≈ int′ i
  int-int′ (+ n) = nat-mult n
  int-int′ -[1+ n ] = -‿cong (nat-mult (suc n))

private
  ≡⇒≈ : ∀ {x y} → x E.≡ y → x ≈ y
  ≡⇒≈ E.refl = refl

  -‿distrib-+ : ∀ x y → - (x + y) ≈ - x + - y
  -‿distrib-+ x y = sym (Group.⁻¹-∙-comm x y)

  cancel-one : ∀ a b → (1# + a) - (1# + b) ≈ a - b
  cancel-one a b = trans (+-cong refl (-‿distrib-+ 1# b))
    (trans (Add.interchange 1# a (- 1#) (- b))
      (trans (+-cong (-‿inverseʳ 1#) refl) (+-identityˡ (a - b))))

private
  int′-neg : ∀ i → int′ (ℤ.- i) ≈ - int′ i
  int′-neg (+ zero) = sym Group.ε⁻¹≈ε
  int′-neg (+ suc n) = refl
  int′-neg -[1+ n ] = sym (Group.⁻¹-involutive (mult (suc n)))

  int′-⊖ : ∀ m n → int′ (m ⊖ n) ≈ mult m - mult n
  int′-⊖ zero zero = sym (-‿inverseʳ 0#)
  int′-⊖ (suc m) zero = sym (trans (+-cong refl Group.ε⁻¹≈ε) (+-identityʳ _))
  int′-⊖ zero (suc n) = sym (+-identityˡ _)
  int′-⊖ (suc m) (suc n) = trans (≡⇒≈ (E.cong int′ (ℤP.[1+m]⊖[1+n]≡m⊖n m n)))
    (trans (int′-⊖ m n) (sym (cancel-one (mult m) (mult n))))

  int′-+ : ∀ i j → int′ (i ℤ.+ j) ≈ int′ i + int′ j
  int′-+ (+ m) (+ n) = ×-homo-+ 1# m n
  int′-+ (+ m) -[1+ n ] = int′-⊖ m (suc n)
  int′-+ -[1+ m ] (+ n) = trans (int′-⊖ n (suc m)) (+-comm (mult n) _)
  int′-+ -[1+ m ] -[1+ n ] =
    trans (-‿cong (trans (≡⇒≈ (E.cong mult (E.sym (ℕP.+-suc (suc m) n))))
      (×-homo-+ 1# (suc m) (suc n))))
      (-‿distrib-+ (mult (suc m)) (mult (suc n)))

  private
    int′-pos-* : ∀ m n → int′ (+ m ℤ.* + n) ≈ mult m * mult n
    int′-pos-* m n = trans (≡⇒≈ (E.cong int′ (E.sym (ℤP.pos-* m n)))) (×1-homo-* m n)

    neg-neg-* : ∀ i j → ℤ.- i ℤ.* ℤ.- j E.≡ i ℤ.* j
    neg-neg-* i j = E.trans (E.sym (ℤP.neg-distribˡ-* i (ℤ.- j)))
      (E.trans (E.cong ℤ.-_ (E.sym (ℤP.neg-distribʳ-* i j))) (ℤP.neg-involutive (i ℤ.* j)))

    -x*-y : ∀ x y → - x * - y ≈ x * y
    -x*-y x y = trans (sym (-‿distribˡ-* x (- y)))
      (trans (-‿cong (sym (-‿distribʳ-* x y))) (Group.⁻¹-involutive (x * y)))

  int′-* : ∀ i j → int′ (i ℤ.* j) ≈ int′ i * int′ j
  int′-* (+ m) (+ n) = int′-pos-* m n
  int′-* (+ m) -[1+ n ] =
    trans (≡⇒≈ (E.cong int′ (E.sym (ℤP.neg-distribʳ-* (+ m) (+ suc n)))))
      (trans (int′-neg (+ m ℤ.* + suc n))
        (trans (-‿cong (int′-pos-* m (suc n))) (-‿distribʳ-* (mult m) _)))
  int′-* -[1+ m ] (+ n) =
    trans (≡⇒≈ (E.cong int′ (E.sym (ℤP.neg-distribˡ-* (+ suc m) (+ n)))))
      (trans (int′-neg (+ suc m ℤ.* + n))
        (trans (-‿cong (int′-pos-* (suc m) n)) (-‿distribˡ-* _ (mult n))))
  int′-* -[1+ m ] -[1+ n ] =
    trans (≡⇒≈ (E.cong int′ (neg-neg-* (+ suc m) (+ suc n))))
      (trans (int′-pos-* (suc m) (suc n)) (sym (-x*-y _ _)))


  transfer₂ : ∀ {f : ℤ → ℤ → ℤ} {g : Carrier → Carrier → Carrier} →
    (∀ {a b c d} → a ≈ b → c ≈ d → g a c ≈ g b d) →
    (∀ i j → int′ (f i j) ≈ g (int′ i) (int′ j)) → ∀ i j → int (f i j) ≈ g (int i) (int j)
  transfer₂ {f} cong h i j = trans (int-int′ (f i j))
    (trans (h i j) (sym (cong (int-int′ i) (int-int′ j))))

int-neg : ∀ i → int (ℤ.- i) ≈ - int i
int-neg i = trans (int-int′ (ℤ.- i)) (trans (int′-neg i) (-‿cong (sym (int-int′ i))))

int-+ : ∀ i j → int (i ℤ.+ j) ≈ int i + int j
int-+ = transfer₂ {f = ℤ._+_} +-cong int′-+

int-* : ∀ i j → int (i ℤ.* j) ≈ int i * int j
int-* = transfer₂ {f = ℤ._*_} *-cong int′-*

almost = fromCommutativeRing R

morphism : CommutativeRing.rawRing ℤP.+-*-commutativeRing -Raw-AlmostCommutative⟶ almost
morphism = record
  { ⟦_⟧ = int ; +-homo = int-+ ; *-homo = int-* ; -‿homo = int-neg
  ; 0-homo = refl ; 1-homo = refl }

private
  coefficient-equal : ∀ i j → Maybe (int i ≈ int j)
  coefficient-equal i j with i ℤP.≟ j
  ... | yes E.refl = just refl
  ... | no _ = nothing

open import Algebra.Solver.Ring (CommutativeRing.rawRing ℤP.+-*-commutativeRing)
  almost morphism coefficient-equal public
