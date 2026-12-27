{-# OPTIONS --safe --without-K #-}
-- The maximum of finitely many natural numbers, with max of the empty family 0.
--
-- `max` is the fold in the idempotent commutative monoid (ℕ , ⊔ , 0). Its universal
-- property,
--   max f ≤ k  ⇔  (∀ i → f i ≤ k)          (`max-≤`, `max-≤⁻¹`),
-- is the one of `Algebra.FibreFold.Adjunction` for the map to one point. There
-- x ≼ y means x = x ⊔ y, which is y ≤ x.
module Algebra.FinMax where

open import Algebra.Bundles using (IdempotentCommutativeMonoid)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_; _⊔_)
open import Data.Nat.Properties using (⊔-0-isCommutativeMonoid; ⊔-idem; ⊔-sel; m≥n⇒m⊔n≡m; m⊔n≡m⇒n≤m)
open import Data.Sum.Base using ([_,_]′)
open import Level using (Level; 0ℓ)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)
open import Algebra.FinSum using (closed)

⊔-0-idempotentCommutativeMonoid : IdempotentCommutativeMonoid 0ℓ 0ℓ
⊔-0-idempotentCommutativeMonoid = record
  { isIdempotentCommutativeMonoid = record { isCommutativeMonoid = ⊔-0-isCommutativeMonoid ; idem = ⊔-idem } }

open IdempotentCommutativeMonoid ⊔-0-idempotentCommutativeMonoid using (commutativeMonoid)
open import Algebra.Properties.CommutativeMonoid.Sum commutativeMonoid using (sum)
open import Algebra.FibreFold.Adjunction ⊔-0-idempotentCommutativeMonoid using (≤-sum; sum-≤)

private variable
  p : Level
  n k : ℕ

max : (Fin n → ℕ) → ℕ
max = sum

max-≤ : ∀ (f : Fin n → ℕ) → (∀ i → f i ≤ k) → max f ≤ k
max-≤ f h = m⊔n≡m⇒n≤m (sym (≤-sum {g = f} (λ i → sym (m≥n⇒m⊔n≡m (h i)))))

max-≤⁻¹ : ∀ (f : Fin n → ℕ) → max f ≤ k → ∀ i → f i ≤ k
max-≤⁻¹ f h i = m⊔n≡m⇒n≤m (sym (sum-≤ {g = f} (sym (m≥n⇒m⊔n≡m h)) i))

≤-max : ∀ (f : Fin n → ℕ) i → f i ≤ max f
≤-max f i = m⊔n≡m⇒n≤m (sym (sum-≤ {g = f} (sym (⊔-idem (max f))) i))

-- A property of 0 and of every f i holds for the maximum, which is one of them.
max-closed : ∀ (P : ℕ → Set p) → P 0 → (f : Fin n → ℕ) → (∀ i → P (f i)) → P (max f)
max-closed P p0 f = closed P step p0 {f = f}
  where
  step : ∀ {x y} → P x → P y → P (x ⊔ y)
  step {x} {y} px py = [ (λ e → subst P (sym e) px) , (λ e → subst P (sym e) py) ]′ (⊔-sel x y)
