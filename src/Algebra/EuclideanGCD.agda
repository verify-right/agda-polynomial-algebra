------------------------------------------------------------------------
-- Extended Euclidean algorithm in any ring with a Euclidean division
--
-- R is a commutative ring with a size function into ℕ such that size 0
-- characterises zero, and for size b ≠ 0 a division a = q b + r with
-- size r < size b.  Then every a, b have a greatest common divisor
-- g = s a + t b: it divides a and b, and every common divisor divides g
-- (`greatest`).  Termination is by the size of the second argument.
--
-- No decidable equality on R is assumed; zero-testing goes through the
-- size.  Instances: ℤ with |·|, the Gaussian integers with the norm
-- (NumberTheory.GaussianGCD), polynomials over a field with the degree
-- (compare Algebra.Polynomial.Euclid, which predates this module).
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
-- Chapter II, §5 (Euclidean rings are principal; g.c.d. as a linear
-- combination).  Mathlib: `EuclideanDomain.gcd_eq_gcd_ab`.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Relation.Binary.PropositionalEquality as ≡

module Algebra.EuclideanGCD
  {c ℓ} (R : CommutativeRing c ℓ)
  (let open CommutativeRing R)
  (size : Carrier → ℕ)
  (size-zero : ∀ b → size b ≡ 0 → b ≈ 0#)
  (divide : ∀ a b → size b ≢ 0 →
            Σ[ q ∈ Carrier ] Σ[ r ∈ Carrier ] (a ≈ q * b + r) × (size r < size b))
  where

open import Data.Nat.Properties as ℕP using (≤-trans)
open import Data.Integer.Base using (+_)
open import Level using (_⊔_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

infix 4 _∣_
_∣_ : Carrier → Carrier → Set (c ⊔ ℓ)
x ∣ y = Σ[ k ∈ Carrier ] y ≈ k * x

∣-refl : ∀ x → x ∣ x
∣-refl x = 1# , sym (*-identityˡ x)

∣-zero : ∀ x → x ∣ 0#
∣-zero x = 0# , sym (zeroˡ x)

∣-resp : ∀ {x y y′} → y ≈ y′ → x ∣ y → x ∣ y′
∣-resp y≈y′ (k , y≈kx) = k , trans (sym y≈y′) y≈kx

∣-trans : ∀ {x y z} → x ∣ y → y ∣ z → x ∣ z
∣-trans {x} {y} {z} (k , y≈) (l , z≈) =
  l * k , trans z≈ (trans (*-cong refl y≈) (sym (*-assoc l k x)))

-- Divisibility is closed under linear combinations.
∣-linear : ∀ {x y z} s t → x ∣ y → x ∣ z → x ∣ (s * y + t * z)
∣-linear {x} {y} {z} s t (k , y≈) (l , z≈) = s * k + t * l , (begin
  s * y + t * z             ≈⟨ +-cong (*-cong refl y≈) (*-cong refl z≈) ⟩
  s * (k * x) + t * (l * x) ≈⟨ solve 5 (λ s t k l x → s :* (k :* x) :+ t :* (l :* x)
                                          := (s :* k :+ t :* l) :* x) refl s t k l x ⟩
  (s * k + t * l) * x       ∎)

record GCD (a b : Carrier) : Set (c ⊔ ℓ) where
  field
    g s t  : Carrier
    bezout : g ≈ s * a + t * b
    left   : g ∣ a
    right  : g ∣ b

greatest : ∀ {a b} (G : GCD a b) {e} → e ∣ a → e ∣ b → e ∣ GCD.g G
greatest G e∣a e∣b = ∣-resp (sym bezout) (∣-linear s t e∣a e∣b)
  where open GCD G

private
  -- One Euclidean step: a gcd of b and r = a − q b is a gcd of a and b.
  step : ∀ {a b q r} → a ≈ q * b + r → GCD b r → GCD a b
  step {a} {b} {q} {r} a≈ G = record
    { g = g ; s = t ; t = s - t * q
    ; bezout = begin
        g                         ≈⟨ bezout ⟩
        s * b + t * r             ≈⟨ +-cong refl (*-cong refl r≈) ⟩
        s * b + t * (a - q * b)   ≈⟨ solve 5 (λ s t a q b →
                                       s :* b :+ t :* (a :- q :* b)
                                     := t :* a :+ (s :- t :* q) :* b) refl s t a q b ⟩
        t * a + (s - t * q) * b   ∎
    ; left  = ∣-resp (sym (trans a≈ (solve 3 (λ q b r → q :* b :+ r
                                    := q :* b :+ con (+ 1) :* r) refl q b r)))
                (∣-linear q 1# left right)
    ; right = left }
    where
    open GCD G
    r≈ : r ≈ a - q * b
    r≈ = begin
      r                   ≈⟨ solve 2 (λ r x → r := (x :+ r) :- x) refl r (q * b) ⟩
      (q * b + r) - q * b ≈⟨ +-cong (sym a≈) refl ⟩
      a - q * b           ∎

  base : ∀ a {b} → b ≈ 0# → GCD a b
  base a b≈0 = record
    { g = a ; s = 1# ; t = 0#
    ; bezout = solve 2 (λ a b → a := con (+ 1) :* a :+ con (+ 0) :* b) refl a _
    ; left = ∣-refl a
    ; right = ∣-resp (sym b≈0) (∣-zero a) }

  suc≢0 : ∀ {m} → suc m ≢ 0
  suc≢0 ()

  -- Recursion on a bound for size b.
  go : ∀ n a b → size b < n → GCD a b
  go (suc n) a b sb<n with size b in eq
  ... | zero  = base a (size-zero b eq)
  ... | suc k with divide a b (λ e → suc≢0 (≡.trans (≡.sym eq) e))
  ...   | q , r , a≈ , sr<sb =
          step a≈ (go n b r (≤-trans (≡.subst (size r <_) eq sr<sb) (ℕP.≤-pred sb<n)))

gcd : ∀ a b → GCD a b
gcd a b = go (suc (size b)) a b ℕP.≤-refl
