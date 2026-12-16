{-# OPTIONS --safe --without-K #-}
-- A polynomial with fewer than n coefficients that vanishes at n points whose pairwise differences are units is zero
-- (over any commutative ring; no integral domain is needed). This is the injectivity half of Lagrange interpolation at
-- unit-separated nodes (the multiplicity-one case of the Hermite jet map).
-- Proof: p(a) = 0 gives p = q·(X − a) (`Polynomial.ListTaylor.jet⇒divides` with m = 1); q vanishes at the other nodes since
-- (b − a) is a unit, and q has one coefficient fewer (`Lt-factor`, the divisor is monic); induct on the node list.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.UnitNodeVanishing {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R
open import Polynomial.HermiteJets R using (coeff0-taylor′)
open CommutativeRing R using (Carrier; 0#; 1#; _+_; _*_; -_; _≈_; refl; sym; trans; zeroˡ; zeroʳ)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; *-assoc to *ᴿ-assoc; +-inverseʳ to +-inverseʳᴿ; +-comm to +ᴿ-comm; +-assoc to +ᴿ-assoc; +-identityˡ to +ᴿ-identityˡ)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as ≡
open import Data.Product.Base using (Σ; _,_; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R) as RR

Unit : Carrier → Set (c ⊔ ℓ)
Unit x = Σ Carrier (λ y → x * y ≈ 1#)

-- A node list with unit differences between earlier and later nodes.
data Sep : List Carrier → Set (c ⊔ ℓ) where
  sep-nil  : Sep []
  sep-cons : ∀ {a as} → All (λ b → Unit (b + (- a))) as → Sep as → Sep (a ∷ as)

Lt : ℕ → Poly → Set ℓ
Lt n p = ∀ i → n ≤ i → coeff p i ≈ 0#

coeff-length : ∀ q k → length q ≤ k → coeff q k ≈ 0#
coeff-length [] k _ = refl
coeff-length (x ∷ q) (suc k) (s≤s l) = coeff-length q k l

unit-cancel : ∀ {x u} → Unit u → x * u ≈ 0# → x ≈ 0#
unit-cancel {x} {u} (v , uv) xu = trans (sym (CommutativeRing.*-identityʳ R x)) (trans (*ᴿ-cong refl (sym uv)) (trans (sym (*ᴿ-assoc x u v)) (trans (*ᴿ-cong xu refl) (zeroˡ v))))

-- p(a) = 0 ⇒ p = q·(X − a).
pow-one : ∀ g → pow g 1 ≈ₚ g
pow-one g = *-identityʳ g

root-jet : ∀ a p → eval p a ≈ 0# → ∀ k → k < 1 → coeff (taylor a p) k ≈ 0#
root-jet a p z zero _ = trans (coeff0-taylor′ a p) z
root-jet a p z (suc k) (s≤s ())

root-factor : ∀ a p → eval p a ≈ 0# → Σ Poly (λ q → p ≈ₚ q *ₚ minus a)
root-factor a p z = step (jet⇒divides a p 1 (root-jet a p z))
  where
  step : pow (minus a) 1 ∣ p → Σ Poly (λ q → p ≈ₚ q *ₚ minus a)
  step d = _∣_.quotient d , ≈-trans (_∣_.equation d) (*-cong (≈-refl {_∣_.quotient d}) (pow-one (minus a)))

eval-minus : ∀ a b → eval (minus a) b ≈ b + (- a)
eval-minus a b = begin
  (- a) + b * (1# + b * 0#)  ≈⟨ +ᴿ-cong refl (*ᴿ-cong refl (CommutativeRing.+-cong R refl (zeroʳ b))) ⟩
  (- a) + b * (1# + 0#)      ≈⟨ +ᴿ-cong refl (*ᴿ-cong refl (CommutativeRing.+-identityʳ R 1#)) ⟩
  (- a) + b * 1#             ≈⟨ +ᴿ-cong refl (CommutativeRing.*-identityʳ R b) ⟩
  (- a) + b                  ≈⟨ +ᴿ-comm _ _ ⟩
  b + (- a) ∎

-- Coefficient suc k of q·(X − a).
coeff-minus : ∀ q a k → coeff (q *ₚ minus a) (suc k) ≈ (- a) * coeff q (suc k) + coeff q k
coeff-minus q a k = trans (at step (suc k)) (trans (coeff-+ ((- a) · q) (0# ∷ q *ₚ (1# ∷ [])) (suc k))
  (+ᴿ-cong (coeff-· (- a) q (suc k)) (at (*-identityʳ q) k)))
  where step = *-cons q (- a) (1# ∷ [])

-- The monic divisor X − a lowers the coefficient bound by one.
Lt-factor : ∀ n a q → Lt (suc n) (q *ₚ minus a) → Lt n q
Lt-factor n a q lt k n≤k = go (length q) k n≤k (NP.m≤n+m (length q) k)
  where
  go : ∀ j k → n ≤ k → length q ≤ k ℕ.+ j → coeff q k ≈ 0#
  go zero k n≤k l = coeff-length q k (≡.subst (length q ≤_) (NP.+-identityʳ k) l)
  go (suc j) k n≤k l = begin
    coeff q k                                  ≈⟨ sym (+ᴿ-identityˡ _) ⟩
    0# + coeff q k                             ≈⟨ +ᴿ-cong (sym (zeroʳ (- a))) refl ⟩
    (- a) * 0# + coeff q k                     ≈⟨ +ᴿ-cong (*ᴿ-cong refl (sym tail)) refl ⟩
    (- a) * coeff q (suc k) + coeff q k        ≈⟨ sym (coeff-minus q a k) ⟩
    coeff (q *ₚ minus a) (suc k)               ≈⟨ lt (suc k) (s≤s n≤k) ⟩
    0# ∎
    where tail = go j (suc k) (NP.≤-step n≤k) (≡.subst (length q ≤_) (NP.+-suc k j) l)

-- Vanishing at unit-separated nodes.
zero-of-values : ∀ as → Sep as → ∀ p → Lt (length as) p → All (λ a → eval p a ≈ 0#) as → p ≈ₚ []
zero-of-values [] sep p lt [] = coeffs (λ k → lt k z≤n)
zero-of-values (a ∷ as) (sep-cons units sep) p lt (pa ∷ rest) = finish (root-factor a p pa)
  where
  finish : Σ Poly (λ q → p ≈ₚ q *ₚ minus a) → p ≈ₚ []
  finish (q , e) = ≈-trans e (≈-trans (*-cong qz ≈-refl) (zero-* (minus a) ≈-refl))
    where
    ltq : Lt (length as) q
    ltq = Lt-factor (length as) a q (λ k l → trans (at (≈-sym e) k) (lt k l))
    vq : ∀ {bs} → All (λ b → Unit (b + (- a))) bs → All (λ b → eval p b ≈ 0#) bs → All (λ b → eval q b ≈ 0#) bs
    vq [] [] = []
    vq {b ∷ _} (u ∷ us) (z ∷ zs) = unit-cancel u (trans (sym (chain b)) z) ∷ vq us zs
      where chain : ∀ b → eval p b ≈ eval q b * (b + (- a))
            chain b = trans (eval-cong {p} {q *ₚ minus a} b e) (trans (eval-* q (minus a) b) (*ᴿ-cong refl (eval-minus a b)))
    qz : q ≈ₚ []
    qz = zero-of-values as sep q ltq (vq units rest)
