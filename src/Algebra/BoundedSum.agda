{-# OPTIONS --safe --without-K #-}
-- Sums Σ_{i<n} f i in a monoid, characterised by their computation rules.
--
-- Let M be a monoid. A function S with
--     S 0 f = ε   and   S (n+1) f = S n f ∙ f n                                          (`IsSum`)
-- is determined by these two rules (`unique`), so its laws can be proved from them, for every definition of S at once.
-- `related` is the main lemma: a relation R that contains (ε , ε) and is preserved by ∙ holds between two sums when it
-- holds between their terms. Congruence (`cong`), vanishing (`vanishes`), images under a homomorphism (`hom`),
-- monotonicity and closure properties such as divisibility (`closed`) are instances.
-- `head`, `split`, `extend` and `single` use associativity and units only. Additivity (`∙-homo`) and exchange of two
-- sums (`swap`) also need commutativity.
module Algebra.BoundedSum where

open import Level using (Level; _⊔_)
open import Algebra.Bundles using (Monoid; CommutativeMonoid)
open import Algebra.Morphism.Structures using (IsMonoidHomomorphism)
import Algebra.Properties.CommutativeSemigroup as CommutativeSemigroup
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _+_; z≤n; s≤s⁻¹)
import Data.Nat.Properties as ℕ
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_)

private variable
  c ℓ d ℓ′ r : Level

-- The computation rules.
record IsSum (M : Monoid c ℓ) (S : ℕ → (ℕ → Monoid.Carrier M) → Monoid.Carrier M) : Set (c ⊔ ℓ) where
  open Monoid M
  field
    at-zero : ∀ f → S 0 f ≈ ε
    at-suc  : ∀ n f → S (suc n) f ≈ S n f ∙ f n

private
  below : ∀ {n i} → i < n → i < suc n
  below = ℕ.m<n⇒m<1+n

-- Related terms have related sums.
related : (M : Monoid c ℓ) (N : Monoid d ℓ′) → let module M = Monoid M ; module N = Monoid N in
  ∀ {S T} → IsSum M S → IsSum N T → (R : M.Carrier → N.Carrier → Set r) →
  (∀ {a a′ b b′} → a M.≈ a′ → b N.≈ b′ → R a′ b′ → R a b) →
  R M.ε N.ε → (∀ {a a′ b b′} → R a b → R a′ b′ → R (a M.∙ a′) (b N.∙ b′)) →
  ∀ n {f g} → (∀ i → i < n → R (f i) (g i)) → R (S n f) (T n g)
related M N s t R resp Rε R∙ zero h = resp (IsSum.at-zero s _) (IsSum.at-zero t _) Rε
related M N s t R resp Rε R∙ (suc n) h = resp (IsSum.at-suc s n _) (IsSum.at-suc t n _)
  (R∙ (related M N s t R resp Rε R∙ n (λ i i<n → h i (below i<n))) (h n (ℕ.n<1+n n)))

-- A homomorphism maps a sum to the sum of the images.
hom : (M : Monoid c ℓ) (N : Monoid d ℓ′) → let module M = Monoid M ; module N = Monoid N in
  ∀ {S T φ} → IsSum M S → IsSum N T → IsMonoidHomomorphism M.rawMonoid N.rawMonoid φ →
  ∀ n f → φ (S n f) N.≈ T n (λ i → φ (f i))
hom M N {φ = φ} s t φ-hom n f = related M N s t (λ a b → φ a N.≈ b)
  (λ e e′ h → N.trans (φ.⟦⟧-cong e) (N.trans h (N.sym e′))) φ.ε-homo
  (λ h h′ → N.trans (φ.homo _ _) (N.∙-cong h h′)) n (λ i _ → N.refl)
  where module N = Monoid N ; module φ = IsMonoidHomomorphism φ-hom

module Laws (M : Monoid c ℓ) {S} (s : IsSum M S) where
  open Monoid M
  open IsSum s

  cong : ∀ n {f g} → (∀ i → i < n → f i ≈ g i) → S n f ≈ S n g
  cong = related M M s s _≈_ (λ e e′ h → trans e (trans h (sym e′))) refl ∙-cong

  closed : (P : Carrier → Set r) → (∀ {a a′} → a ≈ a′ → P a′ → P a) → P ε → (∀ {a a′} → P a → P a′ → P (a ∙ a′)) →
    ∀ n {f} → (∀ i → i < n → P (f i)) → P (S n f)
  closed P resp Pε P∙ n {f} h = related M M s s (λ a _ → P a) (λ e _ → resp e) Pε P∙ n {f} {f} h

  vanishes : ∀ n {f} → (∀ i → i < n → f i ≈ ε) → S n f ≈ ε
  vanishes = closed (_≈ ε) trans refl (λ h h′ → trans (∙-cong h h′) (identityˡ ε))

  unique : ∀ {T} → IsSum M T → ∀ n f → S n f ≈ T n f
  unique t n f = related M M s t _≈_ (λ e e′ h → trans e (trans h (sym e′))) refl ∙-cong n (λ i _ → refl)

  -- The first term.
  head : ∀ n f → S (suc n) f ≈ f 0 ∙ S n (λ i → f (suc i))
  head zero f = trans (at-suc 0 f) (trans (∙-congʳ (at-zero f))
    (trans (identityˡ _) (sym (trans (∙-congˡ (at-zero _)) (identityʳ _)))))
  head (suc n) f = trans (at-suc (suc n) f) (trans (∙-congʳ (head n f))
    (trans (assoc _ _ _) (∙-congˡ (sym (at-suc n _)))))

  -- Σ_{i<m+n} f i = Σ_{i<m} f i ∙ Σ_{i<n} f (m+i).
  split : ∀ m n f → S (m + n) f ≈ S m f ∙ S n (λ i → f (m + i))
  split zero n f = sym (trans (∙-congʳ (at-zero f)) (identityˡ _))
  split (suc m) n f = trans (head (m + n) f) (trans (∙-congˡ (split m n (λ i → f (suc i))))
    (trans (sym (assoc _ _ _)) (∙-congʳ (sym (head m f)))))

  -- Terms equal to ε at the end can be dropped.
  extend : ∀ n m f → n ≤ m → (∀ i → n ≤ i → i < m → f i ≈ ε) → S m f ≈ S n f
  extend n zero f z≤n z = refl
  extend n (suc m) f n≤1+m z with ℕ.m≤n⇒m<n∨m≡n n≤1+m
  ... | inj₂ ≡.refl = refl
  ... | inj₁ n<1+m = trans (at-suc m f) (trans (∙-cong
    (extend n m f (s≤s⁻¹ n<1+m) (λ i n≤i i<m → z i n≤i (below i<m))) (z m (s≤s⁻¹ n<1+m) (ℕ.n<1+n m))) (identityʳ _))

  -- A sum with one term different from ε.
  single : ∀ n f q → q < n → (∀ i → i < n → i ≢ q → f i ≈ ε) → S n f ≈ f q
  single (suc n) f q q<1+n off with ℕ.<-cmp q n
  ... | tri< q<n _ _ = trans (at-suc n f) (trans (∙-cong (single n f q q<n (λ i i<n → off i (below i<n)))
    (off n (ℕ.n<1+n n) (ℕ.>⇒≢ q<n))) (identityʳ _))
  ... | tri≈ _ ≡.refl _ = trans (at-suc n f) (trans (∙-congʳ (vanishes n (λ i i<n → off i (below i<n) (ℕ.<⇒≢ i<n))))
    (identityˡ _))
  ... | tri> _ _ n<q = ⊥-elim (ℕ.<⇒≱ n<q (s≤s⁻¹ q<1+n))

module CommutativeLaws (M : CommutativeMonoid c ℓ) {S} (s : IsSum (CommutativeMonoid.monoid M) S) where
  open CommutativeMonoid M
  open CommutativeSemigroup commutativeSemigroup using (interchange)
  open IsSum s
  open Laws monoid s public

  ∙-homo : ∀ n f g → S n (λ i → f i ∙ g i) ≈ S n f ∙ S n g
  ∙-homo zero f g = trans (at-zero _) (sym (trans (∙-cong (at-zero f) (at-zero g)) (identityˡ ε)))
  ∙-homo (suc n) f g = trans (at-suc n _) (trans (∙-congʳ (∙-homo n f g))
    (trans (interchange _ _ _ _) (sym (∙-cong (at-suc n f) (at-suc n g)))))

  swap : ∀ m n (f : ℕ → ℕ → Carrier) → S m (λ i → S n (f i)) ≈ S n (λ j → S m (λ i → f i j))
  swap zero n f = trans (at-zero _) (sym (vanishes n (λ j _ → at-zero _)))
  swap (suc m) n f = trans (at-suc m _) (trans (∙-congʳ (swap m n f))
    (trans (sym (∙-homo n _ (f m))) (cong n (λ j _ → sym (at-suc m _)))))
