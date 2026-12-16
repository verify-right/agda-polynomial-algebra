{-# OPTIONS --safe --without-K #-}
-- Dwork's criterion over A = ℤ[x₀,…,x_{k−1}] with the Frobenius lift σ(F) = F(x₀^p,…,x_{k−1}^p), p prime.
-- Hypotheses of `Polynomial.Dwork` are discharged by `Polynomial.WittFrobenius.frobenius-lift` (p ∣ σF − F^p)
-- and `Polynomial.Cancellation.multi-cancel` (p is cancellable in ℤ[x]).
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Polynomial.WittDwork (k n : ℕ) (prime : Prime (suc n)) where

open import Data.Integer.Base using (+_)
import Data.Integer.Properties as ℤP
import Relation.Binary.PropositionalEquality as ≡
open import Data.Product.Base using (_,_)
open import Polynomial.Multivariate ℤP.+-*-commutativeRing using (Multi; embed; embed-hom; subst; subst-hom)
import Polynomial.WittFrobenius k (suc n) prime as WF
import Polynomial.Cancellation as C
open import Algebra.Bundles using (CommutativeRing)
private module A = CommutativeRing (Multi k)
open import Algebra.Properties.Semiring.Mult A.semiring using (_×_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Empty using (⊥-elim)
open import Polynomial.IntegerSolver (Multi k) using (solve; _:=_; _:+_; _:*_; :-_; con)
private module EH = IsRingHomomorphism (embed-hom k)

-- embed (+ m) = m·1.
embed-nat : ∀ m → embed k (+ m) A.≈ (m × A.1#)
embed-nat ℕ.zero = EH.0#-homo
embed-nat (suc m) = A.trans (EH.+-homo (+ 1) (+ m)) (A.+-cong EH.1#-homo (embed-nat m))

σ : A.Carrier → A.Carrier
σ F = subst k k F WF.ρQ

open import Polynomial.Dwork (Multi k) n σ (subst-hom k k WF.ρQ) public
open import Polynomial.GhostLift (Multi k) using (N)
open import Polynomial.GhostSum (Multi k) using (_∣ᴬ_; ∣-from-cong)

open import Algebra.Properties.Semiring.Exp A.semiring using (_^_)
import Polynomial.ModIdeal (Multi k) (suc n × A.1#) as MI

-- p ∣ σF − F^p.
frob-div : ∀ F → N n ∣ᴬ (σ F A.+ A.- (F ^ suc n))
frob-div F = go (MI.trans′ (WF.frobenius-lift F) (WF.pow-agree F (suc n)))
  where
  go : σ F MI.≈ᵖ (F ^ suc n) → N n ∣ᴬ (σ F A.+ A.- (F ^ suc n))
  go r = ∣-from-cong (MI.witness r) (MI.equation r)

-- p cancels in ℤ[x].
cancel-p : ∀ x y → N n A.* x A.≈ N n A.* y → x A.≈ y
cancel-p x y e = C.multi-cancel k (+ suc n) (λ ()) x y
  (A.trans (A.*-cong (embed-nat (suc n)) A.refl) (A.trans e (A.sym (A.*-cong (embed-nat (suc n)) A.refl))))

open WithFrobenius frob-div public
open Unique cancel-p public
