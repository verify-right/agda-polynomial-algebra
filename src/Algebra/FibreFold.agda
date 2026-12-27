{-# OPTIONS --safe --without-K #-}
-- Folds over the fibres of a map of finite sets, in a commutative monoid.
--
-- For f : Fin n → Fin m and w : Fin n → M,
--   push f w j = the fold of w i over all i with f i = j.
-- Fibre sums are the case (M , + , 0) and fibre products the case (M , · , 1).
--   `push-id`, `push-∘`   push is functorial
--   `push-total`          the fold of push f w is the fold of w
--   `fibre-cong`          push f w j depends only on w over j
--   `beck-chevalley`      push q (w ∘ p) = push f w ∘ g for a pullback square
-- `Algebra.FibreFold.Homomorphism` adds the laws for homomorphisms, and
-- `Algebra.FibreFold.Adjunction` the universal property for an idempotent monoid.
--
-- For w i = |A i| in ℕ, push f w j counts the disjoint union of the A i with
-- f i = j when the operation is +, and their product when it is ·. These are the
-- left and right Kan extensions of the family A along f between discrete
-- categories. The counting statement is not formalized here.
-- Reference: S. Mac Lane, Categories for the Working Mathematician, 2nd ed.,
-- §X.3 (pointwise Kan extensions).
open import Algebra.Bundles using (CommutativeMonoid)
module Algebra.FibreFold {c ℓ} (M : CommutativeMonoid c ℓ) where

open CommutativeMonoid M
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_)
open import Algebra.Properties.CommutativeMonoid.Sum M using (sum; sum-cong-≋; sum-replicate-zero; ∑-comm; ∑-distrib-+)
open import Algebra.FinSumSupport monoid using (sum-zeros; sum-single)
open import Algebra.FibreFold.Pullback using (Pullback)

private variable
  n m k : ℕ

------------------------------------------------------------------------
-- A value if a condition holds, and ε otherwise

when : Bool → Carrier → Carrier
when b x = if b then x else ε

when-cong : ∀ b {x y} → x ≈ y → when b x ≈ when b y
when-cong true  e = e
when-cong false _ = refl

when-∙ : ∀ b x y → when b (x ∙ y) ≈ when b x ∙ when b y
when-∙ true  _ _ = refl
when-∙ false _ _ = sym (identityˡ ε)

when-comm : ∀ a b x → when a (when b x) ≈ when b (when a x)
when-comm true  _     _ = refl
when-comm false true  _ = refl
when-comm false false _ = refl

when-sum : ∀ b (g : Fin n → Carrier) → when b (sum g) ≈ sum (λ i → when b (g i))
when-sum     true  _ = refl
when-sum {n} false _ = sym (sum-replicate-zero n)

-- Folding over the j with a = j, or over the i with i = a, selects g a.
point : ∀ (a : Fin n) (g : Fin n → Carrier) → sum (λ j → when (does (a ≟ j)) (g j)) ≈ g a
point a g = trans (sum-single _ a off) here
  where
  off : ∀ j → j ≢ a → when (does (a ≟ j)) (g j) ≈ ε
  off j j≢a with a ≟ j
  ... | yes a≡j = ⊥-elim (j≢a (E.sym a≡j))
  ... | no _    = refl
  here : when (does (a ≟ a)) (g a) ≈ g a
  here with a ≟ a
  ... | yes _  = refl
  ... | no a≢a = ⊥-elim (a≢a E.refl)

pointˡ : ∀ (a : Fin n) (g : Fin n → Carrier) → sum (λ i → when (does (i ≟ a)) (g i)) ≈ g a
pointˡ {n} a g = trans (sum-cong-≋ {n} swap) (point a g)
  where
  swap : ∀ i → when (does (i ≟ a)) (g i) ≈ when (does (a ≟ i)) (g i)
  swap i with i ≟ a | a ≟ i
  ... | yes _   | yes _   = refl
  ... | yes i≡a | no a≢i  = ⊥-elim (a≢i (E.sym i≡a))
  ... | no i≢a  | yes a≡i = ⊥-elim (i≢a (E.sym a≡i))
  ... | no _    | no _    = refl

------------------------------------------------------------------------
-- The fold over a fibre

push : (Fin n → Fin m) → (Fin n → Carrier) → Fin m → Carrier
push f w j = sum (λ i → when (does (f i ≟ j)) (w i))

fibre-cong : ∀ (f : Fin n → Fin m) {w v : Fin n → Carrier} j → (∀ i → f i ≡ j → w i ≈ v i) → push f w j ≈ push f v j
fibre-cong {n} f {w} {v} j e = sum-cong-≋ {n} term
  where
  term : ∀ i → when (does (f i ≟ j)) (w i) ≈ when (does (f i ≟ j)) (v i)
  term i with f i ≟ j
  ... | yes fi≡j = e i fi≡j
  ... | no _     = refl

push-cong : ∀ (f : Fin n → Fin m) {w v : Fin n → Carrier} → (∀ i → w i ≈ v i) → ∀ j → push f w j ≈ push f v j
push-cong f e j = fibre-cong f j (λ i _ → e i)

push-∙ : ∀ (f : Fin n → Fin m) (w v : Fin n → Carrier) j → push f (λ i → w i ∙ v i) j ≈ push f w j ∙ push f v j
push-∙ {n} f w v j = trans (sum-cong-≋ {n} (λ i → when-∙ (does (f i ≟ j)) (w i) (v i))) (∑-distrib-+ {n} _ _)

-- The value x at i goes to the value x at f i.
push-point : ∀ (f : Fin n → Fin m) i x j → push f (λ t → when (does (t ≟ i)) x) j ≈ when (does (f i ≟ j)) x
push-point {n} f i x j = trans (sum-cong-≋ {n} (λ t → when-comm (does (f t ≟ j)) (does (t ≟ i)) x))
  (pointˡ i (λ t → when (does (f t ≟ j)) x))

push-id : ∀ (w : Fin n → Carrier) j → push (λ i → i) w j ≈ w j
push-id w j = pointˡ j w

push-∘ : ∀ (f : Fin n → Fin m) (g : Fin m → Fin k) (w : Fin n → Carrier) j → push g (push f w) j ≈ push (g ∘ f) w j
push-∘ {n} {m} f g w j = trans (sum-cong-≋ {m} (λ y → when-sum {n} (does (g y ≟ j)) (λ i → when (does (f i ≟ y)) (w i))))
  (trans (∑-comm {m} {n} (λ y i → when (does (g y ≟ j)) (when (does (f i ≟ y)) (w i))))
  (sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {m} (λ y → when-comm (does (g y ≟ j)) (does (f i ≟ y)) (w i)))
    (point (f i) (λ y → when (does (g y ≟ j)) (w i))))))

push-total : ∀ (f : Fin n → Fin m) (w : Fin n → Carrier) → sum (push f w) ≈ sum w
push-total {n} {m} f w = trans (∑-comm {m} {n} (λ j i → when (does (f i ≟ j)) (w i)))
  (sum-cong-≋ {n} (λ i → point (f i) (λ _ → w i)))

------------------------------------------------------------------------
-- Base change

module _ {n m k l} {p : Fin l → Fin n} {q : Fin l → Fin m} {f : Fin n → Fin k} {g : Fin m → Fin k}
         (P : Pullback p q f g) where
  open Pullback P

  beck-chevalley : ∀ (w : Fin n → Carrier) y → push q (w ∘ p) y ≈ push f w (g y)
  beck-chevalley w y = trans (sym (push-total p (λ t → when (does (q t ≟ y)) (w (p t))))) (sum-cong-≋ {n} over)
    where
    -- At most one t lies over (x , y), and one does exactly when f x = g y.
    over : ∀ x → push p (λ t → when (does (q t ≟ y)) (w (p t))) x ≈ when (does (f x ≟ g y)) (w x)
    over x with f x ≟ g y
    ... | no fx≢gy = sum-zeros _ none
      where
      none : ∀ t → when (does (p t ≟ x)) (when (does (q t ≟ y)) (w (p t))) ≈ ε
      none t with p t ≟ x | q t ≟ y
      ... | yes E.refl | yes E.refl = ⊥-elim (fx≢gy (commutes t))
      ... | yes _      | no _       = refl
      ... | no _       | _          = refl
    ... | yes e with lift x y e
    ...   | s , E.refl , E.refl = trans (sum-single _ s off) here
      where
      off : ∀ t → t ≢ s → when (does (p t ≟ p s)) (when (does (q t ≟ q s)) (w (p t))) ≈ ε
      off t t≢s with p t ≟ p s | q t ≟ q s
      ... | yes p≡ | yes q≡ = ⊥-elim (t≢s (unique p≡ q≡))
      ... | yes _  | no _   = refl
      ... | no _   | _      = refl
      here : when (does (p s ≟ p s)) (when (does (q s ≟ q s)) (w (p s))) ≈ w (p s)
      here with p s ≟ p s | q s ≟ q s
      ... | yes _ | yes _ = refl
      ... | yes _ | no ≢  = ⊥-elim (≢ E.refl)
      ... | no ≢  | _     = ⊥-elim (≢ E.refl)
