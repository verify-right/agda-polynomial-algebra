{-# OPTIONS --safe --without-K #-}
-- Truncated Witt addition on sequences over B = ℤ[x₀..x_{K−1}, y₀..y_{K−1}, z₀..z_{K−1}], by evaluating the polynomials
-- S_i of `Polynomial.WittAddition` at pairs of sequences. Properties are proved for coordinates i < K:
--   `ghost-SW`   w_m(u ⊞ v) = w_m(u) + w_m(v)   (m < K),
--   `SW-assoc`   (u ⊞ v) ⊞ w = u ⊞ (v ⊞ w)      (coordinates i < K).
-- Proof of associativity: both sides have ghost components w_m(u)+w_m(v)+w_m(w) for m < K, and w_m, m ≤ M, determine
-- the coordinates i ≤ M (`Unique.ghost-injective-upto`; p is cancellable in ℤ[x]).
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Polynomial.WittAssoc (K n : ℕ) (prime : Prime (suc n)) where

open import Data.Fin.Base using (Fin; splitAt; toℕ)
open import Data.Sum.Base using ([_,_]′)
import Data.Integer.Properties as ℤP
import Relation.Binary.PropositionalEquality as ≡
open import Polynomial.Multivariate ℤP.+-*-commutativeRing using (Multi; embed; subst; subst-hom; subst-var)
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.WittAddition K n prime as W2
private
  k2 = K ℕ.+ K
  k3 = (K ℕ.+ K) ℕ.+ K
  module B = CommutativeRing (Multi k3)
  module A2 = CommutativeRing (Multi k2)
import Polynomial.WittDwork k3 n prime as W3
import Polynomial.WittDwork k2 n prime as D2
import Polynomial.GhostMap
open import Algebra.Morphism.Structures using (IsRingHomomorphism)

-- Evaluation of a polynomial in 2K variables at a pair of sequences.
ρ : (ℕ → B.Carrier) → (ℕ → B.Carrier) → Fin k2 → B.Carrier
ρ u v j = [ (λ a → u (toℕ a)) , (λ a → v (toℕ a)) ]′ (splitAt K j)

ev : (ℕ → B.Carrier) → (ℕ → B.Carrier) → A2.Carrier → B.Carrier
ev u v F = subst k2 k3 F (ρ u v)

SW : (ℕ → B.Carrier) → (ℕ → B.Carrier) → ℕ → B.Carrier
SW u v i = ev u v (W2.S i)

ev-hom : ∀ u v → IsRingHomomorphism (CommutativeRing.rawRing (Multi k2)) B.rawRing (ev u v)
ev-hom u v = subst-hom k2 k3 (ρ u v)

module GM (u v : ℕ → B.Carrier) = Polynomial.GhostMap (Multi k2) (Multi k3) n (ev u v) (ev-hom u v)

open import Data.Nat.Base using (_<_)
open import Data.Nat.Properties using (_≟_)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_; fromℕ<)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; toℕ-fromℕ<)
open import Data.Nat.Properties using () renaming (_<?_ to _<?ⁿ_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)

≡→≈ : ∀ {a b} → a ≡.≡ b → a B.≈ b
≡→≈ ≡.refl = B.refl

ev-X : ∀ u v i → i < K → ev u v (W2.X i) B.≈ u i
ev-X u v i i<K with i <?ⁿ K
... | yes i<K′ = B.trans (subst-var k2 k3 (ρ u v) (fromℕ< i<K′ ↑ˡ K))
    (≡→≈ (≡.trans (≡.cong [ (λ a → u (toℕ a)) , (λ a → v (toℕ a)) ]′ (splitAt-↑ˡ K (fromℕ< i<K′) K))
                  (≡.cong u (toℕ-fromℕ< i<K′))))
... | no ¬ = ⊥-elim (¬ i<K)

ev-Y : ∀ u v i → i < K → ev u v (W2.Y i) B.≈ v i
ev-Y u v i i<K with i <?ⁿ K
... | yes i<K′ = B.trans (subst-var k2 k3 (ρ u v) (K ↑ʳ fromℕ< i<K′))
    (≡→≈ (≡.trans (≡.cong [ (λ a → u (toℕ a)) , (λ a → v (toℕ a)) ]′ (splitAt-↑ʳ K K (fromℕ< i<K′)))
                  (≡.cong v (toℕ-fromℕ< i<K′))))
... | no ¬ = ⊥-elim (¬ i<K)

private module H u v = IsRingHomomorphism (ev-hom u v)

-- w_m(u ⊞ v) = w_m(u) + w_m(v) for m < K.
ghost-SW : ∀ u v m → m < K → W3.ghost m (SW u v) B.≈ W3.ghost m u B.+ W3.ghost m v
ghost-SW u v m m<K = B.trans (B.sym (GM.ghost-map u v m W2.S))
  (B.trans (H.⟦⟧-cong u v (W2.ghost-S m))
  (B.trans (H.+-homo u v (D2.ghost m W2.X) (D2.ghost m W2.Y))
  (B.+-cong (B.trans (GM.ghost-map u v m W2.X) (W3.ghost-ext m _ u (λ i i≤m → ev-X u v i (lt i≤m))))
            (B.trans (GM.ghost-map u v m W2.Y) (W3.ghost-ext m _ v (λ i i≤m → ev-Y u v i (lt i≤m)))))))
  where
  lt : ∀ {i} → i ℕ.≤ m → i < K
  lt i≤m = ℕ.s≤s i≤m |> λ si≤sm → Data.Nat.Properties.≤-trans si≤sm m<K
    where open import Function.Base using (_|>_)
          import Data.Nat.Properties

private
  lt-trans : ∀ {i m} → i ℕ.≤ m → m < K → i < K
  lt-trans i≤m m<K = Data.Nat.Properties.≤-trans (ℕ.s≤s i≤m) m<K
    where import Data.Nat.Properties

-- Witt addition is associative on coordinates i < K.
SW-assoc : ∀ u v w i → i < K → SW (SW u v) w i B.≈ SW u (SW v w) i
SW-assoc u v w i i<K = W3.ghost-injective-upto i _ _ h i (Data.Nat.Properties.≤-refl)
  where
  import Data.Nat.Properties
  h : ∀ m → m ℕ.≤ i → W3.ghost m (SW (SW u v) w) B.≈ W3.ghost m (SW u (SW v w))
  h m m≤i = B.trans (ghost-SW (SW u v) w m m<K)
    (B.trans (B.+-cong (ghost-SW u v m m<K) B.refl)
    (B.trans (B.+-assoc _ _ _)
    (B.trans (B.+-cong B.refl (B.sym (ghost-SW v w m m<K)))
             (B.sym (ghost-SW u (SW v w) m m<K)))))
    where m<K = lt-trans m≤i i<K

------------------------------------------------------------------------
-- Witt multiplication and distributivity.

PW : (ℕ → B.Carrier) → (ℕ → B.Carrier) → ℕ → B.Carrier
PW u v i = ev u v (W2.P i)

-- w_m(u ⊠ v) = w_m(u) · w_m(v) for m < K.
ghost-PW : ∀ u v m → m < K → W3.ghost m (PW u v) B.≈ W3.ghost m u B.* W3.ghost m v
ghost-PW u v m m<K = B.trans (B.sym (GM.ghost-map u v m W2.P))
  (B.trans (H.⟦⟧-cong u v (W2.ghost-P m))
  (B.trans (H.*-homo u v (D2.ghost m W2.X) (D2.ghost m W2.Y))
  (B.*-cong (B.trans (GM.ghost-map u v m W2.X) (W3.ghost-ext m _ u (λ i i≤m → ev-X u v i (lt-trans i≤m m<K))))
            (B.trans (GM.ghost-map u v m W2.Y) (W3.ghost-ext m _ v (λ i i≤m → ev-Y u v i (lt-trans i≤m m<K)))))))

-- Witt multiplication distributes over addition (coordinates i < K).
PW-distrib : ∀ u v w i → i < K → PW w (SW u v) i B.≈ SW (PW w u) (PW w v) i
PW-distrib u v w i i<K = W3.ghost-injective-upto i _ _ h i (Data.Nat.Properties.≤-refl)
  where
  import Data.Nat.Properties
  h : ∀ m → m ℕ.≤ i → W3.ghost m (PW w (SW u v)) B.≈ W3.ghost m (SW (PW w u) (PW w v))
  h m m≤i = B.trans (ghost-PW w (SW u v) m m<K)
    (B.trans (B.*-cong B.refl (ghost-SW u v m m<K))
    (B.trans (B.distribˡ _ _ _)
    (B.trans (B.+-cong (B.sym (ghost-PW w u m m<K)) (B.sym (ghost-PW w v m m<K)))
             (B.sym (ghost-SW (PW w u) (PW w v) m m<K)))))
    where m<K = lt-trans m≤i i<K

-- Witt multiplication is associative and commutative on coordinates i < K.
PW-assoc : ∀ u v w i → i < K → PW (PW u v) w i B.≈ PW u (PW v w) i
PW-assoc u v w i i<K = W3.ghost-injective-upto i _ _ h i (Data.Nat.Properties.≤-refl)
  where
  import Data.Nat.Properties
  h : ∀ m → m ℕ.≤ i → W3.ghost m (PW (PW u v) w) B.≈ W3.ghost m (PW u (PW v w))
  h m m≤i = B.trans (ghost-PW (PW u v) w m m<K)
    (B.trans (B.*-cong (ghost-PW u v m m<K) B.refl)
    (B.trans (B.*-assoc _ _ _)
    (B.trans (B.*-cong B.refl (B.sym (ghost-PW v w m m<K)))
             (B.sym (ghost-PW u (PW v w) m m<K)))))
    where m<K = lt-trans m≤i i<K

-- Commutativity on sequences (coordinates i < K).
SW-comm : ∀ u v i → i < K → SW u v i B.≈ SW v u i
SW-comm u v i i<K = W3.ghost-injective-upto i _ _ h i (Data.Nat.Properties.≤-refl)
  where
  import Data.Nat.Properties
  h : ∀ m → m ℕ.≤ i → W3.ghost m (SW u v) B.≈ W3.ghost m (SW v u)
  h m m≤i = B.trans (ghost-SW u v m m<K) (B.trans (B.+-comm _ _) (B.sym (ghost-SW v u m m<K)))
    where m<K = lt-trans m≤i i<K

PW-comm : ∀ u v i → i < K → PW u v i B.≈ PW v u i
PW-comm u v i i<K = W3.ghost-injective-upto i _ _ h i (Data.Nat.Properties.≤-refl)
  where
  import Data.Nat.Properties
  h : ∀ m → m ℕ.≤ i → W3.ghost m (PW u v) B.≈ W3.ghost m (PW v u)
  h m m≤i = B.trans (ghost-PW u v m m<K) (B.trans (B.*-comm _ _) (B.sym (ghost-PW v u m m<K)))
    where m<K = lt-trans m≤i i<K

------------------------------------------------------------------------
-- Units: 0 = (0,0,…) and 1 = (1,0,0,…).

zeroS oneS : ℕ → B.Carrier
zeroS _ = B.0#
oneS ℕ.zero = B.1#
oneS (suc _) = B.0#

open import Algebra.Properties.Semiring.Exp B.semiring using (_^_)
import Data.Nat.Properties as NP

private
  pow0 : ∀ e → ℕ.NonZero e → B.0# ^ e B.≈ B.0#
  pow0 (suc e) _ = B.zeroˡ _
  one^ : ∀ e → B.1# ^ e B.≈ B.1#
  one^ ℕ.zero = B.refl
  one^ (suc e) = B.trans (B.*-cong B.refl (one^ e)) (B.*-identityˡ _)

ghost-zeroS : ∀ m → W3.ghost m zeroS B.≈ B.0#
ghost-zeroS m = B.trans (go (suc m)) B.refl
  where
  open import Polynomial.GhostSum (Multi k3) using (∑; ∑-cong)
  go : ∀ j → ∑ j (W3.term m zeroS) B.≈ B.0#
  go ℕ.zero = B.refl
  go (suc j) = B.trans (B.+-cong (go j) (B.trans (B.*-cong B.refl (pow0 (suc n ℕ.^ (m ℕ.∸ j)) (NP.m^n≢0 (suc n) (m ℕ.∸ j)))) (B.zeroʳ _))) (B.+-identityˡ _)

ghost-oneS : ∀ m → W3.ghost m oneS B.≈ B.1#
ghost-oneS m = go m
  where
  open import Polynomial.GhostSum (Multi k3) using (∑)
  zero-term : ∀ j → W3.term m oneS (suc j) B.≈ B.0#
  zero-term j = B.trans (B.*-cong B.refl (pow0 (suc n ℕ.^ (m ℕ.∸ suc j)) (NP.m^n≢0 (suc n) (m ℕ.∸ suc j)))) (B.zeroʳ _)
  first : W3.term m oneS ℕ.zero B.≈ B.1#
  first = B.trans (B.*-cong B.refl (one^ (suc n ℕ.^ (m ℕ.∸ ℕ.zero)))) (B.*-identityˡ _)
  go : ∀ j → ∑ (suc j) (W3.term m oneS) B.≈ B.1#
  go ℕ.zero = B.trans (B.+-identityˡ _) first
  go (suc j) = B.trans (B.+-cong (go j) (zero-term j)) (B.+-identityʳ _)

SW-zero : ∀ u i → i < K → SW u zeroS i B.≈ u i
SW-zero u i i<K = W3.ghost-injective-upto i _ _ h i (Data.Nat.Properties.≤-refl)
  where
  import Data.Nat.Properties
  h : ∀ m → m ℕ.≤ i → W3.ghost m (SW u zeroS) B.≈ W3.ghost m u
  h m m≤i = B.trans (ghost-SW u zeroS m (lt-trans m≤i i<K)) (B.trans (B.+-cong B.refl (ghost-zeroS m)) (B.+-identityʳ _))

PW-one : ∀ u i → i < K → PW u oneS i B.≈ u i
PW-one u i i<K = W3.ghost-injective-upto i _ _ h i (Data.Nat.Properties.≤-refl)
  where
  import Data.Nat.Properties
  h : ∀ m → m ℕ.≤ i → W3.ghost m (PW u oneS) B.≈ W3.ghost m u
  h m m≤i = B.trans (ghost-PW u oneS m (lt-trans m≤i i<K)) (B.trans (B.*-cong B.refl (ghost-oneS m)) (B.*-identityʳ _))

-- Negation: coordinates of the sequence with ghost components −w_m(u), given by Dwork's construction.
negS : (ℕ → B.Carrier) → ℕ → B.Carrier
negS u = W3.Construct.coordinate (λ m → B.- W3.ghost m u) (W3.Dwork-neg (W3.Dwork-ghost u))

ghost-negS : ∀ u m → W3.ghost m (negS u) B.≈ B.- W3.ghost m u
ghost-negS u = W3.Construct.dwork-construct (λ m → B.- W3.ghost m u) (W3.Dwork-neg (W3.Dwork-ghost u))

-- u ⊞ (−u) = 0 for coordinates i < K.
SW-neg : ∀ u i → i < K → SW u (negS u) i B.≈ B.0#
SW-neg u i i<K = B.trans (W3.ghost-injective-upto i _ zeroS h i (Data.Nat.Properties.≤-refl)) B.refl
  where
  import Data.Nat.Properties
  h : ∀ m → m ℕ.≤ i → W3.ghost m (SW u (negS u)) B.≈ W3.ghost m zeroS
  h m m≤i = B.trans (ghost-SW u (negS u) m (lt-trans m≤i i<K))
    (B.trans (B.+-cong B.refl (ghost-negS u m))
    (B.trans (B.-‿inverseʳ _) (B.sym (ghost-zeroS m))))

-- Annihilation: u ⊠ 0 = 0.
PW-zero : ∀ u i → i < K → PW u zeroS i B.≈ B.0#
PW-zero u i i<K = W3.ghost-injective-upto i _ zeroS h i (Data.Nat.Properties.≤-refl)
  where
  import Data.Nat.Properties
  h : ∀ m → m ℕ.≤ i → W3.ghost m (PW u zeroS) B.≈ W3.ghost m zeroS
  h m m≤i = B.trans (ghost-PW u zeroS m (lt-trans m≤i i<K))
    (B.trans (B.*-cong B.refl (ghost-zeroS m)) (B.trans (B.zeroʳ _) (B.sym (ghost-zeroS m))))
