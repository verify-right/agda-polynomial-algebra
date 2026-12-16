{-# OPTIONS --safe --without-K #-}
-- The Taylor coefficients of a polynomial given by its coefficient vector are a linear combination of those of the monomials:
--     coeff (taylor a (tabulate c)) j  =  Σ_{k<d} c_k · coeff (taylor a Xᵏ) j.
-- So the jet map c ↦ (coeff (taylor aᵢ P) j) is the matrix J (i,j) k = coeff (taylor aᵢ Xᵏ) j applied to c; its entries are the
-- Hasse derivatives C(k,j) aᵏ⁻ʲ of the monomials, but the proof needs no binomial formula.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.TabulateTaylor {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R
open CommutativeRing R using (Carrier; 0#; 1#; _+_; _*_; -_; _≈_; refl; sym; trans; zeroˡ; zeroʳ)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; +-identityʳ to +ᴿ-identityʳ; +-identityˡ to +ᴿ-identityˡ;
            *-identityʳ to *ᴿ-identityʳ; distribˡ to distribˡᴿ; *-comm to *ᴿ-comm; *-assoc to *ᴿ-assoc; +-assoc to +ᴿ-assoc; +-comm to +ᴿ-comm)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; []; _∷_; tabulate)
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R)

-- Finite sums indexed by Fin d.
csum : ∀ d → (Fin d → Carrier) → Carrier
csum zero    f = 0#
csum (suc d) f = f zero + csum d (λ k → f (suc k))

csum-cong : ∀ d {f g : Fin d → Carrier} → (∀ k → f k ≈ g k) → csum d f ≈ csum d g
csum-cong zero    e = refl
csum-cong (suc d) e = +ᴿ-cong (e zero) (csum-cong d (λ k → e (suc k)))

csum-+ : ∀ d (f g : Fin d → Carrier) → csum d (λ k → f k + g k) ≈ csum d f + csum d g
csum-+ zero f g = sym (+ᴿ-identityʳ 0#)
csum-+ (suc d) f g = trans (+ᴿ-cong refl (csum-+ d (λ k → f (suc k)) (λ k → g (suc k))))
  (S.solve 4 (λ a b c d → (a :+ c) :+ (b :+ d) := (a :+ b) :+ (c :+ d)) refl (f zero) (csum d (λ k → f (suc k))) (g zero) (csum d (λ k → g (suc k))))

csum-* : ∀ d x (f : Fin d → Carrier) → csum d (λ k → x * f k) ≈ x * csum d f
csum-* zero x f = sym (zeroʳ x)
csum-* (suc d) x f = trans (+ᴿ-cong refl (csum-* d x (λ k → f (suc k)))) (sym (distribˡᴿ x (f zero) (csum d (λ k → f (suc k)))))

-- A coefficient sequence shifted up by one place.
shiftc : (ℕ → Carrier) → ℕ → Carrier
shiftc f zero    = 0#
shiftc f (suc j) = f j

-- Coefficient j of (X + a)·q.
coeff-plus : ∀ a q j → coeff (plus a *ₚ q) j ≈ a * coeff q j + shiftc (coeff q) j
coeff-plus a q j = trans (coeff-*-cons a (1# ∷ []) q j) (+ᴿ-cong refl (low j))
  where
  low : ∀ j → coeff (0# ∷ (1# ∷ []) *ₚ q) j ≈ shiftc (coeff q) j
  low zero = refl
  low (suc j) = at (*-identityˡ q) j

csum-zero : ∀ d → csum d (λ _ → 0#) ≈ 0#
csum-zero zero = refl
csum-zero (suc d) = trans (+ᴿ-cong refl (csum-zero d)) (+ᴿ-identityʳ 0#)

-- Monomials: taylor a Xᵏ⁺¹ = (X + a)·taylor a Xᵏ.
taylor-pow-suc : ∀ a m → taylor a (pow X (suc m)) ≈ₚ plus a *ₚ taylor a (pow X m)
taylor-pow-suc a m = ≈-trans (compose-* X (pow X m) (plus a)) (*-cong (taylor-X a) ≈-refl)

-- Constant term: taylor a (const 1) = const 1 (coefficient j is 1 at j = 0, else 0).
base : Carrier → ℕ → Carrier
base x zero    = x
base x (suc j) = 0#

Tc : Carrier → ∀ {d} → Fin d → ℕ → Carrier
Tc a k j = coeff (taylor a (pow X (toℕ k))) j

tay-pow-zero : ∀ a j → coeff (taylor a (pow X 0)) j ≈ base 1# j
tay-pow-zero a j = trans (at (compose-const 1# (plus a)) j) (b j)
  where b : ∀ j → coeff (const 1#) j ≈ base 1# j
        b zero = refl
        b (suc j) = refl

-- The linear expansion.
taylor-tabulate : ∀ a d (c : Fin d → Carrier) j →
  coeff (taylor a (tabulate c)) j ≈ csum d (λ k → c k * Tc a k j)
taylor-tabulate a zero c j = refl
taylor-tabulate a (suc d) c j = begin
  coeff (const (c zero) +ₚ plus a *ₚ q) j
    ≈⟨ coeff-+ (const (c zero)) (plus a *ₚ q) j ⟩
  coeff (const (c zero)) j + coeff (plus a *ₚ q) j
    ≈⟨ +ᴿ-cong (base-const j) (coeff-plus a q j) ⟩
  base (c zero) j + (a * coeff q j + shiftc (coeff q) j)
    ≈⟨ +ᴿ-cong (sym (head j)) (+ᴿ-cong (*ᴿ-cong refl (taylor-tabulate a d (λ k → c (suc k)) j)) (shift-ih j)) ⟩
  c zero * Tc a {suc d} zero j + (a * S1 + S2)
    ≈⟨ +ᴿ-cong refl (sym (trans (csum-cong d term) (trans (csum-+ d _ _) (+ᴿ-cong (csum-* d a _) refl)))) ⟩
  c zero * Tc a {suc d} zero j + csum d (λ k → c (suc k) * Tc a (suc k) j) ∎
  where
  q = taylor a (tabulate (λ k → c (suc k)))
  S1 = csum d (λ k → c (suc k) * Tc a k j)
  S2 = csum d (λ k → c (suc k) * shiftc (λ j′ → Tc a k j′) j)
  base-const : ∀ j → coeff (const (c zero)) j ≈ base (c zero) j
  base-const zero = refl
  base-const (suc j) = refl
  head : ∀ j → c zero * Tc a {suc d} zero j ≈ base (c zero) j
  head j = trans (*ᴿ-cong refl (tay-pow-zero a j)) (hb j)
    where hb : ∀ j → c zero * base 1# j ≈ base (c zero) j
          hb zero = *ᴿ-identityʳ _
          hb (suc j) = zeroʳ _
  shift-ih : ∀ j → shiftc (coeff q) j ≈ csum d (λ k → c (suc k) * shiftc (λ j′ → Tc a k j′) j)
  shift-ih zero = sym (trans (csum-cong d (λ k → zeroʳ _)) (csum-zero d))
  shift-ih (suc j) = taylor-tabulate a d (λ k → c (suc k)) j
  term : ∀ k → c (suc k) * Tc a (suc k) j ≈ a * (c (suc k) * Tc a k j) + c (suc k) * shiftc (λ j′ → Tc a k j′) j
  term k = trans (*ᴿ-cong refl (trans (at (taylor-pow-suc a (toℕ k)) j) (coeff-plus a (taylor a (pow X (toℕ k))) j)))
    (S.solve 4 (λ x y z w → x :* (y :* z :+ w) := y :* (x :* z) :+ x :* w) refl (c (suc k)) a (Tc a k j) (shiftc (λ j′ → Tc a k j′) j))

csum-neg : ∀ d (f : Fin d → Carrier) → csum d (λ k → - f k) ≈ - csum d f
csum-neg zero f = trans (sym (CommutativeRing.-‿inverseʳ R 0#)) (+ᴿ-identityˡ (- 0#))
csum-neg (suc d) f = trans (+ᴿ-cong refl (csum-neg d (λ k → f (suc k)))) (sym (S.solve 2 (λ x y → S.:- (x :+ y) := (S.:- x) :+ (S.:- y)) refl (f zero) (csum d (λ k → f (suc k)))))

-- The jet map is additive: the Taylor coefficients of tabulate (x − y) are the differences.
taylor-tabulate-sub : ∀ a d (x y : Fin d → Carrier) j →
  coeff (taylor a (tabulate (λ k → x k + (- y k)))) j ≈ coeff (taylor a (tabulate x)) j + (- coeff (taylor a (tabulate y)) j)
taylor-tabulate-sub a d x y j = begin
  coeff (taylor a (tabulate (λ k → x k + (- y k)))) j
    ≈⟨ taylor-tabulate a d (λ k → x k + (- y k)) j ⟩
  csum d (λ k → (x k + (- y k)) * Tc a k j)
    ≈⟨ csum-cong d (λ k → S.solve 3 (λ x y t → (x :+ S.:- y) :* t := x :* t :+ S.:- (y :* t)) refl (x k) (y k) (Tc a k j)) ⟩
  csum d (λ k → x k * Tc a k j + (- (y k * Tc a k j)))
    ≈⟨ csum-+ d (λ k → x k * Tc a k j) (λ k → - (y k * Tc a k j)) ⟩
  csum d (λ k → x k * Tc a k j) + csum d (λ k → - (y k * Tc a k j))
    ≈⟨ +ᴿ-cong refl (csum-neg d (λ k → y k * Tc a k j)) ⟩
  csum d (λ k → x k * Tc a k j) + (- csum d (λ k → y k * Tc a k j))
    ≈⟨ +ᴿ-cong (sym (taylor-tabulate a d x j)) (CommutativeRing.-‿cong R (sym (taylor-tabulate a d y j))) ⟩
  coeff (taylor a (tabulate x)) j + (- coeff (taylor a (tabulate y)) j) ∎
