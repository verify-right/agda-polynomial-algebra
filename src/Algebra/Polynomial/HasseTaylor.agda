{-# OPTIONS --safe --without-K #-}
-- The Hasse derivative evaluated at a point is a Taylor coefficient.
--
-- H_k g is the coefficient of T^k in g(X + T) (`Algebra.Polynomial.HasseDeriv`); evaluating it at a gives
-- the k-th coefficient of the Taylor expansion of g at a (`Polynomial.ListTaylor.taylor`):
--     eval (hasse k g) a ≡ coeff (taylor a g) k                         (`eval-hasse`).
-- Hence H_k g (a) = 0 for all k < m gives (X − a)^m ∣ g (`vanishing-hasse⇒divides`, by `jet⇒divides`).
-- Proof: induction on g with the recursions `hasse-zero-cons`, `hasse-suc-cons` and the defining
-- equation taylor a (c ∷ p) = c + (X + a)·taylor a p.
-- Reference: Mathlib `Polynomial.hasseDeriv`, `Polynomial.taylor` (Mathlib/Algebra/Polynomial/HasseDeriv.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.HasseTaylor {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.HasseDeriv isRing using (hasse; hasse-cong; hasse-zero-cons; hasse-suc-cons)
open import Polynomial.ListTaylor Ring using (taylor; plus; jet⇒divides; pow; minus)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
private module F = CommutativeRing Ring

eval-X : ∀ a → eval X a ≡ a
eval-X a = trans (cong (0# +_) (trans (cong (a *_) (trans (cong (1# +_) (F.zeroʳ a)) (F.+-identityʳ 1#))) (F.*-identityʳ a))) (F.+-identityˡ a)

-- eval of c + X·h at a.
eval-cons-shape : ∀ c h a → eval (const c +ₚ X *ₚ h) a ≡ c + a * eval h a
eval-cons-shape c h a = trans (eval-+ (const c) (X *ₚ h) a)
  (cong₂ _+_ (trans (cong (c +_) (F.zeroʳ a)) (F.+-identityʳ c))
    (trans (eval-* X h a) (cong (_* eval h a) (eval-X a))))

eval-hasse : ∀ k g a → eval (hasse k g) a ≡ coeff (taylor a g) k
eval-hasse k [] a = eval-zero a (hasse-cong k {[]} ≈-refl)
eval-hasse zero (c ∷ q) a =
  trans (eval-cong a (hasse-zero-cons c q))
    (trans (eval-cons-shape c (hasse 0 q) a)
      (trans (cong (λ t → c + a * t) (eval-hasse zero q a))
        (sym (trans (coeff-+ (const c) (plus a *ₚ taylor a q) 0)
          (cong (c +_) (trans (coeff-*-cons a (1# ∷ []) (taylor a q) 0) (F.+-identityʳ _)))))))
eval-hasse (suc k) (c ∷ q) a =
  trans (eval-cong a (hasse-suc-cons k c q))
    (trans (eval-+ (X *ₚ hasse (suc k) q) (hasse k q) a)
      (trans (cong₂ _+_ (trans (eval-* X (hasse (suc k) q) a) (cong₂ _*_ (eval-X a) (eval-hasse (suc k) q a))) (eval-hasse k q a))
        (sym (trans (coeff-+ (const c) (plus a *ₚ taylor a q) (suc k))
          (trans (F.+-identityˡ _)
            (trans (coeff-*-cons a (1# ∷ []) (taylor a q) (suc k))
              (cong (a * coeff (taylor a q) (suc k) +_) (at (*-identityˡ (taylor a q)) k))))))))

-- Vanishing of H_k g at a for k < m gives (X − a)^m ∣ g.
vanishing-hasse⇒divides : ∀ a g m → (∀ k → k < m → eval (hasse k g) a ≡ 0#) → pow (minus a) m ∣ g
vanishing-hasse⇒divides a g m z = jet⇒divides a g m (λ k k<m → trans (sym (eval-hasse k g a)) (z k k<m))
