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

------------------------------------------------------------------------
-- Units: S(x,0) = x and P(x,1) = x, where 1 = (1,0,0,…).
-- ρ₀ sends x_i ↦ x_i, y_i ↦ 0; ρ₁ sends x_i ↦ x_i, y_0 ↦ 1, y_i ↦ 0 (i>0).

import Data.Nat.Properties as NP
open import Polynomial.GhostSum (Multi k) using (∑; ∑-cong)
open import Algebra.Properties.Semiring.Exp A.semiring using (_^_)
open import Data.Sum.Base using ([_,_]′)

ρ₀ : Fin k → A.Carrier
ρ₀ j = [ var ∘ (_↑ˡ K) , (λ _ → A.0#) ]′ (splitAt K j)
  where open import Function.Base using (_∘_)

zeroSeq : ℕ → A.Carrier
zeroSeq _ = A.0#

ghost-zeroSeq : ∀ m → ghost m zeroSeq A.≈ A.0#
ghost-zeroSeq m = A.trans (∑-cong (suc m) (λ i _ → A.trans (A.*-cong A.refl (pow0 (ℕ.suc n ℕ.^ (m ℕ.∸ i)) (NP.m^n≢0 (suc n) (m ℕ.∸ i)))) (A.zeroʳ _))) (∑-zero (suc m))
  where
  pow0 : ∀ e → ℕ.NonZero e → A.0# ^ e A.≈ A.0#
  pow0 (suc e) _ = A.zeroˡ _
  ∑-zero : ∀ j → ∑ j (λ _ → A.0#) A.≈ A.0#
  ∑-zero ℕ.zero = A.refl
  ∑-zero (suc j) = A.trans (A.+-cong (∑-zero j) A.refl) (A.+-identityˡ _)

ρ₀-hom = subst-hom k k ρ₀

private
  module R0 = IsRingHomomorphism ρ₀-hom
  ρ₀-↑ˡ : ∀ (j : Fin K) → ρ₀ (j ↑ˡ K) ≡.≡ var (j ↑ˡ K)
  ρ₀-↑ˡ j = ≡.cong [ var ∘ (_↑ˡ K) , (λ _ → A.0#) ]′ (splitAt-↑ˡ K j K)
    where open import Function.Base using (_∘_)
  ρ₀-↑ʳ : ∀ (j : Fin K) → ρ₀ (K ↑ʳ j) ≡.≡ A.0#
  ρ₀-↑ʳ j = ≡.cong [ var ∘ (_↑ˡ K) , (λ _ → A.0#) ]′ (splitAt-↑ʳ K K j)
    where open import Function.Base using (_∘_)

ρ₀ᴬ : A.Carrier → A.Carrier
ρ₀ᴬ F = subst k k F ρ₀

ρ₀-X : ∀ i → ρ₀ᴬ (X i) A.≈ X i
ρ₀-X i with i <? K
... | yes i<K = A.trans (subst-var k k ρ₀ (fromℕ< i<K ↑ˡ K)) (≡→≈ (ρ₀-↑ˡ (fromℕ< i<K)))
... | no _ = R0.0#-homo

ρ₀-Y : ∀ i → ρ₀ᴬ (Y i) A.≈ A.0#
ρ₀-Y i with i <? K
... | yes i<K = A.trans (subst-var k k ρ₀ (K ↑ʳ fromℕ< i<K)) (≡→≈ (ρ₀-↑ʳ (fromℕ< i<K)))
... | no _ = R0.0#-homo

module E₀ = Endomorphism ρ₀ᴬ ρ₀-hom

ghost-ρ₀S : ∀ m → ghost m (λ i → ρ₀ᴬ (S i)) A.≈ ghost m X
ghost-ρ₀S m = A.trans (A.sym (E₀.ghost-τ m S))
  (A.trans (R0.⟦⟧-cong (ghost-S m))
  (A.trans (R0.+-homo (ghost m X) (ghost m Y))
  (A.trans (A.+-cong (A.trans (E₀.ghost-τ m X) (ghost-ext m _ X (λ i _ → ρ₀-X i)))
                     (A.trans (E₀.ghost-τ m Y) (A.trans (ghost-ext m _ zeroSeq (λ i _ → ρ₀-Y i)) (ghost-zeroSeq m))))
           (A.+-identityʳ _))))

-- S(x, 0) = x.
S-zero : ∀ i → ρ₀ᴬ (S i) A.≈ X i
S-zero = ghost-injective (λ i → ρ₀ᴬ (S i)) X ghost-ρ₀S
