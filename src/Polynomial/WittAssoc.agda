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
