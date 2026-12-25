{-# OPTIONS --safe --without-K #-}
-- Sums over all words, characterised by their computation rules.
--
-- A word of length n is built from `nil : W 0` by `cons : A n → W n → W (suc n)`, and `L n` sums over the
-- letters A n. A family of functionals S n : (W n → C) → C with
--     S 0 f ≈ f nil   and   S (n+1) f ≈ L n (λ a → S n (λ w → f (cons a w)))               (`IsWordSum`)
-- inherits the laws of the letter sums. `related` is the main lemma: a relation preserved by every letter sum
-- holds between two word sums when it holds between their terms. Congruence (`cong`), closure properties such as
-- vanishing (`closed`), images under a map that commutes with the letter sums (`hom`, `image`), exchange with a
-- functional (`exchange`) and additivity (`binary`) are instances. No law of the values is assumed beyond the
-- laws of L that each lemma names.
--
-- `PairLaws` treats two letters p, q with L f = f p ∙ f q in a commutative monoid; for Bool either order.
module Algebra.WordSum where

open import Level using (Level; _⊔_)
open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Properties.CommutativeSemigroup as CommutativeSemigroup
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Product.Relation.Binary.Pointwise.NonDependent using (×-setoid)
open import Relation.Binary.Bundles using (Setoid)

private variable
  a w c ℓ d ℓ′ r x : Level
  A : ℕ → Set a
  W : ℕ → Set w

-- The computation rules.
record IsWordSum (C : Setoid c ℓ) (nil : W 0) (cons : ∀ {n} → A n → W n → W (suc n))
    (L : ∀ n → (A n → Setoid.Carrier C) → Setoid.Carrier C)
    (S : ∀ n → (W n → Setoid.Carrier C) → Setoid.Carrier C) : Set (Level.levelOfType (W 0) ⊔ c ⊔ ℓ) where
  open Setoid C
  field
    at-nil  : ∀ f → S 0 f ≈ f nil
    at-cons : ∀ n f → S (suc n) f ≈ L n (λ a → S n (λ v → f (cons a v)))

module _ {nil : W 0} {cons : ∀ {n} → A n → W n → W (suc n)} where

  -- Related terms have related sums.
  related : (C : Setoid c ℓ) (D : Setoid d ℓ′) → let module C = Setoid C ; module D = Setoid D in
    ∀ {L M S T} → IsWordSum C nil (λ {n} → cons {n}) L S → IsWordSum D nil (λ {n} → cons {n}) M T → (R : C.Carrier → D.Carrier → Set r) →
    (∀ {p p′ q q′} → p C.≈ p′ → q D.≈ q′ → R p′ q′ → R p q) →
    (∀ n {f g} → (∀ a → R (f a) (g a)) → R (L n f) (M n g)) →
    ∀ n {f g} → (∀ v → R (f v) (g v)) → R (S n f) (T n g)
  related C D s t R resp R-L zero h = resp (IsWordSum.at-nil s _) (IsWordSum.at-nil t _) (h nil)
  related C D s t R resp R-L (suc n) h = resp (IsWordSum.at-cons s n _) (IsWordSum.at-cons t n _)
    (R-L n (λ a → related C D s t R resp R-L n (λ v → h (cons a v))))

  -- A map that commutes with the letter sums maps a word sum to the word sum of the images.
  hom : (C : Setoid c ℓ) (D : Setoid d ℓ′) → let module C = Setoid C ; module D = Setoid D in
    ∀ {L M S T} → IsWordSum C nil (λ {n} → cons {n}) L S → IsWordSum D nil (λ {n} → cons {n}) M T →
    (∀ n {f g} → (∀ a → f a D.≈ g a) → M n f D.≈ M n g) →
    (φ : C.Carrier → D.Carrier) → (∀ {p q} → p C.≈ q → φ p D.≈ φ q) →
    (∀ n f → φ (L n f) D.≈ M n (λ a → φ (f a))) →
    ∀ n f → φ (S n f) D.≈ T n (λ v → φ (f v))
  hom C D s t M-cong φ φ-cong φ-L n f = related C D s t (λ p q → φ p D.≈ q)
    (λ e e′ h → D.trans (φ-cong e) (D.trans h (D.sym e′)))
    (λ m h → D.trans (φ-L m _) (M-cong m h)) n (λ v → D.refl)
    where module D = Setoid D

  module Laws (C : Setoid c ℓ) {L : ∀ n → (A n → Setoid.Carrier C) → Setoid.Carrier C}
    {S : ∀ n → (W n → Setoid.Carrier C) → Setoid.Carrier C} (s : IsWordSum C nil (λ {n} → cons {n}) L S)
    (L-cong : ∀ n {f g} → (∀ a → Setoid._≈_ C (f a) (g a)) → Setoid._≈_ C (L n f) (L n g)) where
    open Setoid C
    open IsWordSum s

    cong : ∀ n {f g} → (∀ v → f v ≈ g v) → S n f ≈ S n g
    cong = related C C s s _≈_ (λ e e′ h → trans e (trans h (sym e′))) L-cong

    closed : (P : Carrier → Set r) → (∀ {p q} → p ≈ q → P q → P p) →
      (∀ n {f} → (∀ a → P (f a)) → P (L n f)) → ∀ n {f} → (∀ v → P (f v)) → P (S n f)
    closed P resp P-L n {f} h = related C C s s (λ p _ → P p) (λ e _ → resp e) (λ m k → P-L m k) n {f} {f} h

    -- The image under a map of the values that commutes with the letter sums.
    image : (φ : Carrier → Carrier) → (∀ {p q} → p ≈ q → φ p ≈ φ q) →
      (∀ n f → φ (L n f) ≈ L n (λ a → φ (f a))) → ∀ n f → φ (S n f) ≈ S n (λ v → φ (f v))
    image = hom C C s s L-cong

    -- Exchange with a functional T that commutes with the letter sums, for instance another sum.
    exchange : {X : Set x} (T : (X → Carrier) → Carrier) →
      (∀ {f g} → (∀ i → f i ≈ g i) → T f ≈ T g) →
      (∀ n (F : A n → X → Carrier) → T (λ i → L n (λ a → F a i)) ≈ L n (λ a → T (F a))) →
      ∀ n (F : W n → X → Carrier) → T (λ i → S n (λ v → F v i)) ≈ S n (λ v → T (F v))
    exchange {X = X} T T-cong T-L = hom power C {T = S} pointwise s L-cong T T-cong T-L
      where
      power : Setoid _ _
      power = record
        { Carrier = X → Carrier ; _≈_ = λ f g → ∀ i → f i ≈ g i
        ; isEquivalence = record { refl = λ _ → refl ; sym = λ h i → sym (h i) ; trans = λ h k i → trans (h i) (k i) } }
      pointwise : IsWordSum power nil (λ {n} → cons {n}) (λ n F i → L n (λ a → F a i)) (λ n F i → S n (λ v → F v i))
      pointwise = record { at-nil = λ f i → at-nil _ ; at-cons = λ n f i → at-cons n _ }

    -- A binary operation that commutes with the letter sums commutes with the word sum.
    binary : (_∙_ : Carrier → Carrier → Carrier) → (∀ {p p′ q q′} → p ≈ p′ → q ≈ q′ → (p ∙ q) ≈ (p′ ∙ q′)) →
      (∀ n f g → L n (λ a → f a ∙ g a) ≈ (L n f ∙ L n g)) →
      ∀ n f g → S n (λ v → f v ∙ g v) ≈ (S n f ∙ S n g)
    binary _∙_ ∙-cong L-∙ n f g = sym (hom (×-setoid C C) C {T = S} pairs s L-cong
      (λ p → proj₁ p ∙ proj₂ p) (λ e → ∙-cong (proj₁ e) (proj₂ e)) (λ m h → sym (L-∙ m _ _)) n (λ v → f v , g v))
      where
      pairs : IsWordSum (×-setoid C C) nil (λ {n} → cons {n}) (λ m h → L m (λ a → proj₁ (h a)) , L m (λ a → proj₂ (h a)))
        (λ m h → S m (λ v → proj₁ (h v)) , S m (λ v → proj₂ (h v)))
      pairs = record { at-nil = λ h → at-nil _ , at-nil _ ; at-cons = λ m h → at-cons m _ , at-cons m _ }

  -- Two letters p and q at each level: S (n+1) f ≈ S n (f ∘ cons p) ∙ S n (f ∘ cons q).
  module PairLaws (M : CommutativeMonoid c ℓ) (p q : ∀ n → A n) {S}
    (s : IsWordSum (CommutativeMonoid.setoid M) nil cons (λ n f → CommutativeMonoid._∙_ M (f (p n)) (f (q n))) S) where
    open CommutativeMonoid M
    open CommutativeSemigroup commutativeSemigroup using (interchange)
    open Laws setoid s (λ n h → ∙-cong (h (p n)) (h (q n))) public

    vanishes : ∀ n {f} → (∀ v → f v ≈ ε) → S n f ≈ ε
    vanishes = closed (_≈ ε) trans (λ _ h → trans (∙-cong (h _) (h _)) (identityˡ ε))

    -- The image under an additive map.
    linear : (φ : Carrier → Carrier) → (∀ {a b} → a ≈ b → φ a ≈ φ b) → (∀ a b → φ (a ∙ b) ≈ φ a ∙ φ b) →
      ∀ n f → φ (S n f) ≈ S n (λ v → φ (f v))
    linear φ φ-cong φ-∙ = image φ φ-cong (λ _ _ → φ-∙ _ _)

    ∙-homo : ∀ n f g → S n (λ v → f v ∙ g v) ≈ S n f ∙ S n g
    ∙-homo = binary _∙_ ∙-cong (λ _ f g → interchange _ _ _ _)
