{-# OPTIONS --safe --without-K #-}
-- Ring homomorphisms commute with ghost components: for τ : A → B,  τ(w_m(x)) = w_m(τ∘x).
-- (`Polynomial.Dwork.Endomorphism` is the case A = B.) Ghost components do not depend on a Frobenius lift, so both
-- sides use the identity lift.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; suc)
module Polynomial.GhostMap {c ℓ c′ ℓ′} (A : CommutativeRing c ℓ) (B : CommutativeRing c′ ℓ′) (n : ℕ)
  (τ : CommutativeRing.Carrier A → CommutativeRing.Carrier B)
  (τ-hom : IsRingHomomorphism (CommutativeRing.rawRing A) (CommutativeRing.rawRing B) τ) where

open import Data.Nat.Base as ℕ using (_∸_) renaming (_^_ to _^ⁿ_)
import Relation.Binary.PropositionalEquality as ≡
import Algebra.Morphism.Construct.Identity as Id
open import Polynomial.GhostLift using ()
import Polynomial.Dwork A n (λ x → x) (Id.isRingHomomorphism (CommutativeRing.rawRing A) (CommutativeRing.refl A)) as DA
import Polynomial.Dwork B n (λ x → x) (Id.isRingHomomorphism (CommutativeRing.rawRing B) (CommutativeRing.refl B)) as DB
private module B = CommutativeRing B
private module T = IsRingHomomorphism τ-hom
open import Algebra.Properties.Semiring.Mult B.semiring using (_×_)
open import Algebra.Properties.Semiring.Exp B.semiring using (_^_; ^-cong)
import Polynomial.GhostSum A as SA
import Polynomial.GhostSum B as SB
open import Polynomial.GhostLift B using (N)
private module A = CommutativeRing A
open import Algebra.Properties.Semiring.Mult A.semiring using () renaming (_×_ to _×ᴬ_)
open import Algebra.Properties.Semiring.Exp A.semiring using () renaming (_^_ to _^ᴬ_)

τ-nat : ∀ k → τ (k ×ᴬ A.1#) B.≈ (k × B.1#)
τ-nat ℕ.zero = T.0#-homo
τ-nat (suc k) = B.trans (T.+-homo A.1# (k ×ᴬ A.1#)) (B.+-cong T.1#-homo (τ-nat k))

τ-pow : ∀ x k → τ (x ^ᴬ k) B.≈ τ x ^ k
τ-pow x ℕ.zero = T.1#-homo
τ-pow x (suc k) = B.trans (T.*-homo x (x ^ᴬ k)) (B.*-cong B.refl (τ-pow x k))

τ-∑ : ∀ k f → τ (SA.∑ k f) B.≈ SB.∑ k (λ i → τ (f i))
τ-∑ ℕ.zero f = T.0#-homo
τ-∑ (suc k) f = B.trans (T.+-homo (SA.∑ k f) (f k)) (B.+-cong (τ-∑ k f) B.refl)

-- τ(w_m(x)) = w_m(τ∘x).
ghost-map : ∀ m x → τ (DA.ghost m x) B.≈ DB.ghost m (λ i → τ (x i))
ghost-map m x = B.trans (τ-∑ (suc m) (DA.term m x))
  (SB.∑-cong (suc m) (λ i _ → B.trans (T.*-homo _ _)
    (B.*-cong (B.trans (τ-pow (suc n ×ᴬ A.1#) i) (^-cong {τ (suc n ×ᴬ A.1#)} {suc n × B.1#} {i} {i} (τ-nat (suc n)) ≡.refl))
              (B.trans (τ-pow (x i) (suc n ^ⁿ (m ∸ i))) B.refl))))
