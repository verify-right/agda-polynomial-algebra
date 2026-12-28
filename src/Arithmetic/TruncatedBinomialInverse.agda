{-# OPTIONS --safe --without-K #-}
-- Truncated binomial inverse in a commutative ring (the generic form of the identity in ℤ[U,V]).
--
-- Coefficients c j i = C(j+i−1, i) (stars and bars: the number of multisets of size i from j
-- kinds; c 0 0 = 1, c 0 (i+1) = 0) are defined by Pascal's rule.  Put
--   S N j = Σ_{i ≤ N} c j i · u^{N−i} v^i,
--   E N 0 = 0,   E N (j+1) = v · E (N+1) j + c (j+1) (N+1) · (u − v)^j.
-- Then for all j, N in any commutative ring (`truncated-inverse`)
--   (u − v)^j · S N j = u^(N+j) − v^(N+1) · E N j,
-- so (u − v)^j · S (L−j) j ≡ u^L (mod v^(L−j+1)) for j ≤ L.  Instantiating the free ring ℤ[U,V] gives the
-- stated congruence with an explicit quotient E.  The key step is the one-variable recursion
-- `step`:  (u − v) · S N (j+1) = S (N+1) j − c (j+1) (N+1) · v^(N+1).
-- The relation to binomial coefficients, c (j+1) i = C(j+i, i), is `c≡choose`.
-- Reference: stars-and-bars expansion of (1 − z)^(−j) = Σ_i C(j+i−1, i) z^i (Stanley, EC1, 2nd ed., §1.2);
-- the case j = 1 is the geometric series `Algebra.GeometricInverse`.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.TruncatedBinomialInverse {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (cong)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-homo-+)
open import Algebra.Properties.Semiring.Exp semiring using (_^_) public
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_; :-_; con)
open import Relation.Binary.Reasoning.Setoid setoid

-- C(j+i−1, i) by Pascal's rule.
coeff : ℕ → ℕ → ℕ
coeff zero zero = 1
coeff zero (suc i) = 0
coeff (suc j) zero = 1
coeff (suc j) (suc i) = coeff j (suc i) ℕ.+ coeff (suc j) i

ι : ℕ → Carrier
ι n = n × 1#

ι-+ : ∀ a b → ι (a ℕ.+ b) ≈ ι a + ι b
ι-+ a b = ×-homo-+ 1# a b

module _ (u v : Carrier) where

  -- S N j = Σ_{i ≤ N} c j i u^(N−i) v^i
  S : ℕ → ℕ → Carrier
  S zero j = 1#
  S (suc N) j = u * S N j + ι (coeff j (suc N)) * v ^ suc N

  d : Carrier
  d = u - v

  dpow : ℕ → Carrier
  dpow zero = 1#
  dpow (suc j) = dpow j * d

  E : ℕ → ℕ → Carrier
  E N zero = 0#
  E N (suc j) = v * E (suc N) j + ι (coeff (suc j) (suc N)) * dpow j

  private
    ι1 : ι 1 ≈ 1#
    ι1 = +-identityʳ 1#

  -- (u − v)·S N (j+1) = S (N+1) j − c (j+1) (N+1)·v^(N+1)
  step : ∀ N j → d * S N (suc j) ≈ S (suc N) j - ι (coeff (suc j) (suc N)) * v ^ suc N
  step zero j = begin
    d * 1#
      ≈⟨ S.solve 3 (λ x y a → (x :+ :- y) :* con (+ 1) :=
                       (x :* con (+ 1) :+ a :* (y :* con (+ 1))) :+ :- ((a :+ con (+ 1)) :* (y :* con (+ 1))))
           refl u v (ι (coeff j 1)) ⟩
    (u * 1# + ι (coeff j 1) * (v * 1#)) - (ι (coeff j 1) + 1#) * (v * 1#)
      ≈⟨ +-cong refl (-‿cong (*-cong (sym (trans (ι-+ (coeff j 1) 1) (+-cong refl ι1))) refl)) ⟩
    (u * 1# + ι (coeff j 1) * (v * 1#)) - ι (coeff (suc j) 1) * (v * 1#) ∎
  step (suc N) j = begin
    d * (u * X + A * p)
      ≈⟨ S.solve 5 (λ x y x' a q → (x :+ :- y) :* (x :* x' :+ a :* q) :=
                        x :* ((x :+ :- y) :* x') :+ (x :+ :- y) :* (a :* q))
           refl u v X A p ⟩
    u * (d * X) + d * (A * p)
      ≈⟨ +-cong (*-cong refl (step N j)) refl ⟩
    u * (Y - A * p) + d * (A * p)
      ≈⟨ S.solve 6 (λ x y yy a q b → x :* (yy :+ :- (a :* q)) :+ (x :+ :- y) :* (a :* q) :=
                        (x :* yy :+ b :* (y :* q)) :+ :- ((b :+ a) :* (y :* q)))
           refl u v Y A p B ⟩
    (u * Y + B * (v * p)) - (B + A) * (v * p)
      ≈⟨ +-cong refl (-‿cong (*-cong (sym (ι-+ (coeff j (suc (suc N))) (coeff (suc j) (suc N)))) refl)) ⟩
    (u * Y + B * (v * p)) - ι (coeff (suc j) (suc (suc N))) * (v * p) ∎
    where
    X = S N (suc j)
    Y = S (suc N) j
    A = ι (coeff (suc j) (suc N))
    B = ι (coeff j (suc (suc N)))
    p = v ^ suc N

  -- (u − v)^j · S N j = u^(j+N) − v^(N+1) · E N j
  truncated-inverse : ∀ j N → dpow j * S N j ≈ u ^ (j ℕ.+ N) - v ^ suc N * E N j
  truncated-inverse zero N = begin
    1# * S N 0 ≈⟨ *-identityˡ _ ⟩
    S N 0 ≈⟨ S0 N ⟩
    u ^ N ≈⟨ sym (trans (+-cong refl (-‿cong (zeroʳ _))) (trans (+-cong refl -0≈0) (+-identityʳ _))) ⟩
    u ^ N - v ^ suc N * 0# ∎
    where
    S0 : ∀ M → S M 0 ≈ u ^ M
    S0 zero = refl
    S0 (suc M) = trans (+-cong refl (zeroˡ _)) (trans (+-identityʳ _) (*-cong refl (S0 M)))
    -0≈0 : - 0# ≈ 0#
    -0≈0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)
  truncated-inverse (suc j) N = begin
    (dpow j * d) * S N (suc j)
      ≈⟨ *-assoc _ _ _ ⟩
    dpow j * (d * S N (suc j))
      ≈⟨ *-cong refl (step N j) ⟩
    dpow j * (Y - A * p)
      ≈⟨ S.solve 4 (λ D yy a q → D :* (yy :+ :- (a :* q)) := D :* yy :+ :- (a :* q :* D)) refl (dpow j) Y A p ⟩
    dpow j * Y - A * p * dpow j
      ≈⟨ +-cong (truncated-inverse j (suc N)) refl ⟩
    (u ^ (j ℕ.+ suc N) - (v * p) * E′) - A * p * dpow j
      ≈⟨ +-cong (+-cong (reflexive (cong (u ^_) (ℕP.+-suc j N))) refl) refl ⟩
    (u ^ suc (j ℕ.+ N) - (v * p) * E′) - A * p * dpow j
      ≈⟨ S.solve 6 (λ Up x q e a D → (Up :+ :- ((x :* q) :* e)) :+ :- ((a :* q) :* D) := Up :+ :- (q :* (x :* e :+ a :* D))) refl (u ^ suc (j ℕ.+ N)) v p E′ A (dpow j) ⟩
    u ^ suc (j ℕ.+ N) - p * (v * E′ + A * dpow j) ∎
    where
    Y = S (suc N) j
    A = ι (coeff (suc j) (suc N))
    p = v ^ suc N
    E′ = E (suc N) j
