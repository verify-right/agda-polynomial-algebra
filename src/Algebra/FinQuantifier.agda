{-# OPTIONS --safe --without-K #-}
-- Boolean quantifiers over Fin n, and the image of a map of finite sets.
--
-- `any` and `all` are the folds in the idempotent commutative monoids
-- (Bool , ∨ , false) and (Bool , ∧ , true). Their introduction and elimination
-- rules are the universal property of `Algebra.FibreFold.Adjunction` for the map to
-- one point; only `any-witness`, which finds an index, needs its own recursion.
--
-- The image of f is the quantifier ∃ along f applied to the full set
-- (`image-push`). So it is the smallest set containing every f x (`image-least`),
-- and the image of g ∘ f is the image under g of the image of f (`image-∘`).
-- Reference: F. W. Lawvere, "Adjointness in foundations", Dialectica 23 (1969).
module Algebra.FinQuantifier where

open import Algebra.Bundles using (IdempotentCommutativeMonoid)
open import Data.Bool.Base using (Bool; true; false; _∨_; _∧_; if_then_else_)
open import Data.Bool.Properties using (∨-idempotentCommutativeMonoid; ∧-idempotentCommutativeMonoid; ∨-zeroʳ; ∨-idem; ∧-idem; ∧-zeroʳ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (any?; _≟_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (∃; _,_)
open import Function.Base using (_∘_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Level using (Level)
open import Relation.Nullary.Decidable using (does)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

private
  module ∨ where
    open IdempotentCommutativeMonoid ∨-idempotentCommutativeMonoid using (commutativeMonoid)
    open import Algebra.Properties.CommutativeMonoid.Sum commutativeMonoid public using (sum; sum-cong-≋; ∑-distrib-+)
    open import Algebra.FibreFold commutativeMonoid public using (push; push-cong; push-∘)
    open import Algebra.FibreFold.Adjunction ∨-idempotentCommutativeMonoid public using (sum-≤; adjunction)
  module ∧ where
    open IdempotentCommutativeMonoid ∧-idempotentCommutativeMonoid using (commutativeMonoid)
    open import Algebra.Properties.CommutativeMonoid.Sum commutativeMonoid public using (sum; sum-cong-≋)
    open import Algebra.FibreFold.Adjunction ∧-idempotentCommutativeMonoid public using (sum-≤; ≤-sum)

private variable
  ℓ : Level
  n m k : ℕ

------------------------------------------------------------------------
-- Some index satisfies p

any : (Fin n → Bool) → Bool
any = ∨.sum

any-cong : ∀ {p q : Fin n → Bool} → (∀ i → p i ≡ q i) → any p ≡ any q
any-cong {n} e = ∨.sum-cong-≋ {n} e

any-∨ : ∀ (p q : Fin n → Bool) → any (λ i → p i ∨ q i) ≡ any p ∨ any q
any-∨ {n} = ∨.∑-distrib-+ {n}

private
  -- p i implies any p.
  absorb : ∀ (p : Fin n → Bool) i → any p ≡ any p ∨ p i
  absorb p = ∨.sum-≤ {g = p} (sym (∨-idem (any p)))

any-intro : ∀ (p : Fin n → Bool) i → p i ≡ true → any p ≡ true
any-intro p i e = trans (absorb p i) (trans (cong (any p ∨_) e) (∨-zeroʳ (any p)))

any-false : ∀ (p : Fin n → Bool) → any p ≡ false → ∀ i → p i ≡ false
any-false p e i = trans (sym (cong (_∨ p i) e)) (trans (sym (absorb p i)) e)

any-witness : ∀ (p : Fin n → Bool) → any p ≡ true → ∃ λ i → p i ≡ true
any-witness {suc n} p e with p zero in e₀
... | true  = zero , e₀
... | false = let i , pi = any-witness (λ i → p (suc i)) e in suc i , pi

-- The standard library search decides the same proposition.
any?-any : ∀ {P : Pred (Fin n) ℓ} (P? : Decidable P) → does (any? P?) ≡ any (λ i → does (P? i))
any?-any {zero}  P? = refl
any?-any {suc n} P? = cong (does (P? zero) ∨_) (any?-any (P? ∘ suc))

------------------------------------------------------------------------
-- Every index satisfies p

all : (Fin n → Bool) → Bool
all = ∧.sum

all-cong : ∀ {p q : Fin n → Bool} → (∀ i → p i ≡ q i) → all p ≡ all q
all-cong {n} e = ∧.sum-cong-≋ {n} e

all-intro : ∀ (p : Fin n → Bool) → (∀ i → p i ≡ true) → all p ≡ true
all-intro p h = sym (∧.≤-sum {g = p} (λ i → sym (h i)))

all-elim : ∀ (p : Fin n → Bool) → all p ≡ true → ∀ i → p i ≡ true
all-elim p e i = sym (∧.sum-≤ {g = p} (sym e) i)

all-false : ∀ (p : Fin n → Bool) i → p i ≡ false → all p ≡ false
all-false p i e = trans (∧.sum-≤ {g = p} (sym (∧-idem (all p))) i) (trans (cong (all p ∧_) e) (∧-zeroʳ (all p)))

------------------------------------------------------------------------
-- The image of a map

-- y = f x for some x.
image : (Fin n → Fin m) → Fin m → Bool
image f y = does (any? (λ x → f x ≟ y))

image-push : ∀ (f : Fin n → Fin m) y → image f y ≡ ∨.push f (λ _ → true) y
image-push f y = trans (any?-any (λ x → f x ≟ y)) (any-cong (λ x → sym (if-true (does (f x ≟ y)))))
  where
  if-true : ∀ b → (if b then true else false) ≡ b
  if-true true  = refl
  if-true false = refl

private
  -- For truth values, x = x ∨ y says that y implies x.
  implies : ∀ {x y} → x ≡ x ∨ y → y ≡ true → x ≡ true
  implies {x} e refl = trans e (∨-zeroʳ x)

  implied : ∀ x y → (y ≡ true → x ≡ true) → x ≡ x ∨ y
  implied true  _     _ = refl
  implied false false _ = refl
  implied false true  h = h refl

-- S contains the image of f exactly when it contains every f x.
image-least : ∀ (f : Fin n → Fin m) (S : Fin m → Bool) →
  (∀ y → image f y ≡ true → S y ≡ true) ⇔ (∀ x → S (f x) ≡ true)
image-least f S = mk⇔
  (λ h x → implies (Equivalence.to adj (λ y → implied (S y) _ (λ e → h y (trans (image-push f y) e))) x) refl)
  (λ h y e → implies (Equivalence.from adj (λ x → implied (S (f x)) true (λ _ → h x)) y) (trans (sym (image-push f y)) e))
  where adj = ∨.adjunction f S (λ _ → true)

image-hit : ∀ (f : Fin n → Fin m) x → image f (f x) ≡ true
image-hit f = Equivalence.to (image-least f (image f)) (λ _ e → e)

image-∘ : ∀ (f : Fin n → Fin m) (g : Fin m → Fin k) z → image (g ∘ f) z ≡ ∨.push g (image f) z
image-∘ f g z = trans (image-push (g ∘ f) z)
  (trans (sym (∨.push-∘ f g (λ _ → true) z)) (∨.push-cong g (λ y → sym (image-push f y)) z))
