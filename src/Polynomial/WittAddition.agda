{-# OPTIONS --safe --without-K #-}
-- Witt addition and multiplication polynomials, from Dwork's criterion.
-- Over A = ℤ[x₀..x_{K−1}, y₀..y_{K−1}] let X, Y be the coordinate sequences (x_i, y_i for i < K and 0 beyond).
-- The ghost sequences w(X)+w(Y) and w(X)·w(Y) satisfy Dwork's congruences, so `dwork-complete` yields coordinate
-- sequences `sumW`, `prodW` with ghost components w_m(X)+w_m(Y), w_m(X)·w_m(Y) for all m, unique by `ghost-injective`.
-- Reference: Hazewinkel, "Witt vectors. Part 1", arXiv:0804.3888, §5.
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Polynomial.WittAddition (K n : ℕ) (prime : Prime (suc n)) where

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
