{-# OPTIONS --safe --without-K #-}
-- Witt addition and multiplication polynomials, from Dwork's criterion.
-- Over A = ℤ[x₀..x_{K−1}, y₀..y_{K−1}] let X, Y be the coordinate sequences (x_i, y_i for i < K and 0 beyond).
-- The ghost sequences w(X)+w(Y) and w(X)·w(Y) satisfy Dwork's congruences, so `dwork-complete` yields coordinate
-- sequences `sumW`, `prodW` with ghost components w_m(X)+w_m(Y), w_m(X)·w_m(Y) for all m, unique by `ghost-injective`.
-- Reference: Hazewinkel, "Witt vectors. Part 1", arXiv:0804.3888, §5.
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Polynomial.WittAddition (K n : ℕ) (prime : Prime (suc n)) where

import Relation.Binary.PropositionalEquality as ≡
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Base using (fromℕ<)
open import Data.Nat.Properties using (_<?_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
import Data.Integer.Properties as ℤP
open import Polynomial.Multivariate ℤP.+-*-commutativeRing using (Multi; var)
open import Algebra.Bundles using (CommutativeRing)
private
  k = K ℕ.+ K
  module A = CommutativeRing (Multi k)
open import Polynomial.WittDwork k n prime

-- Coordinate sequences: x_i (resp. y_i) for i < K, 0 beyond.
X Y : ℕ → A.Carrier
X i with i <? K
... | yes i<K = var (fromℕ< i<K ↑ˡ K)
... | no _ = A.0#
Y i with i <? K
... | yes i<K = var (K ↑ʳ fromℕ< i<K)
... | no _ = A.0#

addDwork : Dwork (λ m → ghost m X A.+ ghost m Y)
addDwork = Dwork-+ (Dwork-ghost X) (Dwork-ghost Y)

mulDwork : Dwork (λ m → ghost m X A.* ghost m Y)
mulDwork = Dwork-* (Dwork-ghost X) (Dwork-ghost Y)

-- Witt addition and multiplication polynomials S_i, P_i.
S P : ℕ → A.Carrier
S = Construct.coordinate (λ m → ghost m X A.+ ghost m Y) addDwork
P = Construct.coordinate (λ m → ghost m X A.* ghost m Y) mulDwork

ghost-S : ∀ m → ghost m S A.≈ ghost m X A.+ ghost m Y
ghost-S = Construct.dwork-construct (λ m → ghost m X A.+ ghost m Y) addDwork

ghost-P : ∀ m → ghost m P A.≈ ghost m X A.* ghost m Y
ghost-P = Construct.dwork-construct (λ m → ghost m X A.* ghost m Y) mulDwork

------------------------------------------------------------------------
≡→≈ : ∀ {a b} → a ≡.≡ b → a A.≈ b
≡→≈ ≡.refl = A.refl

-- Commutativity of Witt addition: S(X,Y) = S(Y,X).
-- Swapping the two blocks of variables is a ring endomorphism τ of A with τ X = Y and τ Y = X. Since τ commutes with
-- ghost components, τ∘S has ghost components w(Y)+w(X) = w(S); by `ghost-injective`, τ∘S = S.

open import Data.Sum.Base using ([_,_]′)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Fin.Base using (splitAt)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Polynomial.Multivariate ℤP.+-*-commutativeRing using (subst; subst-hom; subst-var)

swap : Fin k → Fin k
swap i = [ (K ↑ʳ_) , (_↑ˡ K) ]′ (splitAt K i)

τ : A.Carrier → A.Carrier
τ F = subst k k F (λ i → var (swap i))

τ-hom = subst-hom k k (λ i → var (swap i))
open Endomorphism τ τ-hom

private module TH = IsRingHomomorphism τ-hom

swap-↑ˡ : ∀ (j : Fin K) → swap (j ↑ˡ K) ≡.≡ K ↑ʳ j
swap-↑ˡ j = ≡.cong [ (K ↑ʳ_) , (_↑ˡ K) ]′ (splitAt-↑ˡ K j K)

swap-↑ʳ : ∀ (j : Fin K) → swap (K ↑ʳ j) ≡.≡ j ↑ˡ K
swap-↑ʳ j = ≡.cong [ (K ↑ʳ_) , (_↑ˡ K) ]′ (splitAt-↑ʳ K K j)

τ-X : ∀ i → τ (X i) A.≈ Y i
τ-X i with i <? K
... | yes i<K = A.trans (subst-var k k (λ j → var (swap j)) (fromℕ< i<K ↑ˡ K)) (≡→≈ (≡.cong var (swap-↑ˡ (fromℕ< i<K))))
... | no _ = TH.0#-homo

τ-Y : ∀ i → τ (Y i) A.≈ X i
τ-Y i with i <? K
... | yes i<K = A.trans (subst-var k k (λ j → var (swap j)) (K ↑ʳ fromℕ< i<K)) (≡→≈ (≡.cong var (swap-↑ʳ (fromℕ< i<K))))
... | no _ = TH.0#-homo

private module TH′ = IsRingHomomorphism τ-hom

ghost-τX : ∀ m → ghost m (λ i → τ (X i)) A.≈ ghost m Y
ghost-τX m = ghost-ext m _ Y (λ i _ → τ-X i)

ghost-τY : ∀ m → ghost m (λ i → τ (Y i)) A.≈ ghost m X
ghost-τY m = ghost-ext m _ X (λ i _ → τ-Y i)

ghost-τS : ∀ m → ghost m (λ i → τ (S i)) A.≈ ghost m S
ghost-τS m = A.trans (A.sym (ghost-τ m S))
  (A.trans (TH′.⟦⟧-cong (ghost-S m))
  (A.trans (TH′.+-homo (ghost m X) (ghost m Y))
  (A.trans (A.+-cong (A.trans (ghost-τ m X) (ghost-τX m)) (A.trans (ghost-τ m Y) (ghost-τY m)))
  (A.trans (A.+-comm (ghost m Y) (ghost m X)) (A.sym (ghost-S m))))))

-- Witt addition is commutative: τ S_i = S_i.
S-comm : ∀ i → τ (S i) A.≈ S i
S-comm = ghost-injective (λ i → τ (S i)) S ghost-τS

ghost-τP : ∀ m → ghost m (λ i → τ (P i)) A.≈ ghost m P
ghost-τP m = A.trans (A.sym (ghost-τ m P))
  (A.trans (TH′.⟦⟧-cong (ghost-P m))
  (A.trans (TH′.*-homo (ghost m X) (ghost m Y))
  (A.trans (A.*-cong (A.trans (ghost-τ m X) (ghost-τX m)) (A.trans (ghost-τ m Y) (ghost-τY m)))
  (A.trans (A.*-comm (ghost m Y) (ghost m X)) (A.sym (ghost-P m))))))

-- Witt multiplication is commutative: τ P_i = P_i.
P-comm : ∀ i → τ (P i) A.≈ P i
P-comm = ghost-injective (λ i → τ (P i)) P ghost-τP
