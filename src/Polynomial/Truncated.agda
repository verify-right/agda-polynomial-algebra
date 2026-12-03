{-# OPTIONS --safe --cubical-compatible #-}
-- The truncated ring R[X]/(X^n) and multiplication by X, T a = push 0 a.
-- T is nilpotent, and for k + m = n
--   range Tᵏ = {a | a₀ = ⋯ = a_(k-1) = 0} = kernel Tᵐ.
-- Witnesses are computed: pull is a right inverse of T on its range.
-- Any semiring suffices.
open import Algebra.Bundles using (Semiring)
module Polynomial.Truncated {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (_+_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; lookup)
import Relation.Binary.PropositionalEquality as E
open import Polynomial.Vector R using (_≈ᵖ_)
open import Polynomial.Push

-- Multiplication by X.
T : ∀ {n} → Vec Carrier n → Vec Carrier n
T = push 0#

-- Every coefficient vanishes.
Zero : ∀ {n} → Vec Carrier n → Set ℓ
Zero v = ∀ i → lookup v i ≈ 0#

-- The first k coefficients vanish, that is, a ∈ Xᵏ·R[X]/(X^n).
Low : ∀ {n} → ℕ → Vec Carrier n → Set ℓ
Low zero a = ⊤
Low (suc k) [] = ⊤
Low (suc k) (x ∷ as) = x ≈ 0# × Low k as

low-cong : ∀ {n} k {a b : Vec Carrier n} → a ≈ᵖ b → Low k a → Low k b
low-cong zero h l = tt
low-cong (suc k) {[]} {[]} h l = tt
low-cong (suc k) {x ∷ as} {y ∷ bs} h (x0 , l) =
  trans (sym (h F.zero)) x0 , low-cong k (λ i → h (F.suc i)) l

push-cong : ∀ {n x y} {a b : Vec Carrier n} → x ≈ y → a ≈ᵖ b → push x a ≈ᵖ push y b
push-cong {a = []} {[]} xy h ()
push-cong {a = a ∷ as} {b ∷ bs} xy h F.zero = xy
push-cong {a = a ∷ as} {b ∷ bs} xy h (F.suc i) = push-cong {a = as} {bs} (h F.zero) (λ j → h (F.suc j)) i

push-low : ∀ {n} k x (as : Vec Carrier n) → Low k (x ∷ as) → Low k (push x as)
push-low zero x as l = tt
push-low (suc k) x [] l = tt
push-low (suc k) x (a ∷ as) (x0 , l) = x0 , push-low k a as l

-- The converse while k does not exceed the length of as.
push-low⁻ : ∀ {n} k x (as : Vec Carrier n) → k ≤ n → Low k (push x as) → Low k (x ∷ as)
push-low⁻ zero x as k≤n l = tt
push-low⁻ (suc k) x (a ∷ as) (s≤s k≤n) (x0 , l) = x0 , push-low⁻ k a as k≤n l

-- T maps Low k into Low (k + 1), and back while k + 1 ≤ n.
T-low : ∀ {n} k (a : Vec Carrier n) → Low k a → Low (suc k) (T a)
T-low k [] l = tt
T-low k (x ∷ as) l = refl , push-low k x as l

T-low⁻ : ∀ {n} k (a : Vec Carrier n) → suc k ≤ n → Low (suc k) (T a) → Low k a
T-low⁻ k (x ∷ as) (s≤s k≤n) (_ , l) = push-low⁻ k x as k≤n l

low-iterate : ∀ {n} m k (a : Vec Carrier n) → Low k a → Low (m + k) (iterate T m a)
low-iterate zero k a l = l
low-iterate (suc m) k a l = T-low (m + k) (iterate T m a) (low-iterate m k a l)

-- Low n is the zero vector.
low-full : ∀ {n} k (a : Vec Carrier n) → n ≤ k → Low k a → Zero a
low-full (suc k) (x ∷ as) (s≤s n≤k) (x0 , l) F.zero = x0
low-full (suc k) (x ∷ as) (s≤s n≤k) (x0 , l) (F.suc i) = low-full k as n≤k l i

zero-low : ∀ {n} k (a : Vec Carrier n) → Zero a → Low k a
zero-low zero a z = tt
zero-low (suc k) [] z = tt
zero-low (suc k) (x ∷ as) z = z F.zero , zero-low k as (λ i → z (F.suc i))

-- T is nilpotent: Tⁿ a = 0.
nilpotent : ∀ {n} (a : Vec Carrier n) → Zero (iterate T n a)
nilpotent {n} a = low-full (n + 0) (iterate T n a) (NP.m≤m+n n 0) (low-iterate n 0 a tt)

-- range Tᵏ ⊆ Low k.
range-low : ∀ {n} k (b a : Vec Carrier n) → iterate T k b ≈ᵖ a → Low k a
range-low k b a h = low-cong k h (E.subst (λ j → Low j (iterate T k b)) (NP.+-identityʳ k)
  (low-iterate k 0 b tt))

-- Low k ⊆ range Tᵏ, with the preimage computed by pull.
pull : ∀ {n} → Vec Carrier n → Vec Carrier n
pull [] = []
pull (x ∷ as) = as ∷ʳ 0#

low-nil : ∀ k → Low k []
low-nil zero = tt
low-nil (suc k) = tt

low-snoc : ∀ {n} k (as : Vec Carrier n) → Low k as → Low k (as ∷ʳ 0#)
low-snoc zero as l = tt
low-snoc (suc k) [] l = refl , low-nil k
low-snoc (suc k) (a ∷ as) (a0 , l) = a0 , low-snoc k as l

low-range : ∀ {n} k (a : Vec Carrier n) → Low k a → Σ (Vec Carrier n) (λ b → iterate T k b ≈ᵖ a)
low-range zero a l = a , λ i → refl
low-range (suc k) [] l = [] , λ ()
low-range (suc k) (x ∷ as) (x0 , l) with low-range k (pull (x ∷ as)) (low-snoc k as l)
... | b , h = b , λ i → trans (push-cong {a = iterate T k b} {pull (x ∷ as)} refl h i)
  (E.subst (λ v → lookup v i ≈ lookup (x ∷ as) i) (E.sym (push-snoc 0# as 0#)) (back i))
  where
  back : (0# ∷ as) ≈ᵖ (x ∷ as)
  back F.zero = sym x0
  back (F.suc i) = refl

-- Low k ⊆ kernel Tᵐ when n ≤ m + k.
low-kernel : ∀ {n} m k (a : Vec Carrier n) → n ≤ m + k → Low k a → Zero (iterate T m a)
low-kernel m k a n≤ l = low-full (m + k) (iterate T m a) n≤ (low-iterate m k a l)

-- kernel Tᵐ ⊆ Low k when m + k ≤ n.
kernel-low : ∀ {n} m k (a : Vec Carrier n) → m + k ≤ n → Zero (iterate T m a) → Low k a
kernel-low m k a ≤n z = peel m (zero-low (m + k) (iterate T m a) z) ≤n
  where
  peel : ∀ m → Low (m + k) (iterate T m a) → m + k ≤ _ → Low k a
  peel zero l ≤n = l
  peel (suc m) l ≤n = peel m (T-low⁻ (m + k) (iterate T m a) ≤n l) (NP.<⇒≤ ≤n)
