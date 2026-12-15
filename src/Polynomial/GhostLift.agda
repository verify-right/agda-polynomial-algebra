{-# OPTIONS --safe --without-K #-}
-- Lifting congruences in a commutative ring A (setoid equality), for the base p = n+1 ≥ 1 (primality is not used).
-- Write d ∣ x for x = d·q, and p^k for the k-th power of p·1.
-- (1) `binomial-remainder`:  (b+d)^(k+1) = b^(k+1) + (k+1)·b^k·d + d²·T for some T.
-- (2) `lift-pow`:   p^(j+1) ∣ a − b  ⇒  p^(j+2) ∣ a^p − b^p.
-- (3) `lift-iter`:  p ∣ a − b  ⇒  p^(k+1) ∣ a^(p^k) − b^(p^k).
-- These are the ℤ-statements of agda-tensor-geometry `Arithmetic.GhostLift`, over any commutative ring.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module Polynomial.GhostLift {c ℓ} (A : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open CommutativeRing A
open import Algebra.Properties.Semiring.Mult semiring using (_×_)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Polynomial.IntegerSolver A using (solve; _:=_; _:+_; _:*_; :-_; con)

-- d ∣ x.
infix 4 _∣ᴬ_
_∣ᴬ_ : Carrier → Carrier → Set _
d ∣ᴬ x = Σ Carrier λ q → x ≈ d * q

-- (b+d)^(k+1) = b^(k+1) + (k+1)·b^k·d + d²·T.
binomial-remainder : ∀ b d k → Σ Carrier λ T →
  (b + d) ^ suc k ≈ b ^ suc k + (suc k × 1#) * b ^ k * d + d * d * T
binomial-remainder b d zero = 0# , solve 2 (λ b d → (b :+ d) :* con (+ 1) := b :* con (+ 1) :+ (con (+ 1) :+ con (+ 0)) :* con (+ 1) :* d :+ d :* d :* con (+ 0)) refl b d
binomial-remainder b d (suc k) with binomial-remainder b d k
... | T , ih = (suc k × 1#) * b ^ k + T * (b + d) , trans (*-cong refl ih) (step b d (b ^ k) (suc k × 1#) T)
  where
  step : ∀ b d P c T → (b + d) * (b * P + c * P * d + d * d * T)
       ≈ b * (b * P) + (1# + c) * (b * P) * d + d * d * (c * P + T * (b + d))
  step b d P c T = solve 5 (λ b d P c T → (b :+ d) :* (b :* P :+ c :* P :* d :+ d :* d :* T)
       := b :* (b :* P) :+ (con (+ 1) :+ c) :* (b :* P) :* d :+ d :* d :* (c :* P :+ T :* (b :+ d))) refl b d P c T

------------------------------------------------------------------------
-- Lifting congruence

open import Algebra.Properties.Semiring.Exp semiring using (^-cong)
import Relation.Binary.PropositionalEquality as ≡

-- The base N = p·1 for p = n+1.
N : ℕ → Carrier
N n = suc n × 1#

-- p^(j+1) ∣ a − b  ⇒  p^(j+2) ∣ a^p − b^p.
lift-pow : ∀ n j a b → (N n ^ suc j) ∣ᴬ (a - b) → (N n ^ suc (suc j)) ∣ᴬ (a ^ suc n - b ^ suc n)
lift-pow n j a b (q , eq) with binomial-remainder b (a - b) n
... | T , bin = (b ^ n * q + q * q * (N n ^ j) * T) , result
  where
  W = N n ^ j
  d = a - b
  a≈ : a ≈ b + d
  a≈ = solve 2 (λ a b → a := b :+ (a :+ :- b)) refl a b
  drop : ∀ X u v → (X + u + v) - X ≈ u + v
  drop X u v = solve 3 (λ X u v → (X :+ u :+ v) :+ :- X := u :+ v) refl X u v
  diff : a ^ suc n - b ^ suc n ≈ (N n * b ^ n * d) + d * d * T
  diff = trans (+-cong (^-cong {a} {b + d} {suc n} {suc n} a≈ ≡.refl) refl) (trans (+-cong bin refl) (drop (b ^ suc n) (N n * b ^ n * d) (d * d * T)))
  eqd : d ≈ (N n * W) * q
  eqd = eq
  finish : ∀ Nn B q W T → Nn * B * (Nn * W * q) + (Nn * W * q) * (Nn * W * q) * T
         ≈ (Nn * (Nn * W)) * (B * q + q * q * W * T)
  finish Nn B q W T = solve 5 (λ Nn B q W T → Nn :* B :* (Nn :* W :* q) :+ (Nn :* W :* q) :* (Nn :* W :* q) :* T
         := (Nn :* (Nn :* W)) :* (B :* q :+ q :* q :* W :* T)) refl Nn B q W T
  result : a ^ suc n - b ^ suc n ≈ (N n ^ suc (suc j)) * (b ^ n * q + q * q * W * T)
  result = trans diff (trans (+-cong (*-cong refl eqd) (*-cong (*-cong eqd eqd) refl)) (finish (N n) (b ^ n) q W T))

-- p ∣ a − b  ⇒  p^(k+1) ∣ a^(p^k) − b^(p^k).
open import Algebra.Properties.Semiring.Exp semiring using (^-assocʳ)
import Data.Nat.Properties as NP
open import Data.Nat.Base as ℕ using () renaming (_^_ to _^ⁿ_)

lift-iter : ∀ n k a b → (N n ^ 1) ∣ᴬ (a - b) → (N n ^ suc k) ∣ᴬ (a ^ (suc n ^ⁿ k) - b ^ (suc n ^ⁿ k))
lift-iter n zero a b (q , eq) = q , trans (solve 2 (λ a b → a :* con (+ 1) :+ :- (b :* con (+ 1)) := a :+ :- b) refl a b) eq
lift-iter n (suc k) a b h = r , trans (+-cong (e a) (-‿cong (e b))) eq′
  where
  ih = lift-iter n k a b h
  lp = lift-pow n k (a ^ (suc n ^ⁿ k)) (b ^ (suc n ^ⁿ k)) ih
  r = proj₁ lp
  eq′ = proj₂ lp
  e : ∀ c → c ^ (suc n ^ⁿ suc k) ≈ (c ^ (suc n ^ⁿ k)) ^ suc n
  e c = sym (trans (^-assocʳ c (suc n ^ⁿ k) (suc n)) (^-cong {c} {c} {(suc n ^ⁿ k) ℕ.* suc n} {suc n ^ⁿ suc k} refl (NP.*-comm (suc n ^ⁿ k) (suc n))))
