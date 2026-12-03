{-# OPTIONS --safe --cubical-compatible #-}
-- The ordinary (Cauchy) product of coefficient vectors and its evaluation.
-- The product is a family of coefficients indexed by ℕ; coefficient k is
-- the sum of a_i b_(k-i) over the indices i at which both factors exist.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Convolution {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _<ᵇ_) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as E
open import Data.Bool.Base using (if_then_else_; _∧_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; lookup; tabulate)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mul
open import Algebra.Definitions.RawMonoid +-rawMonoid public using (sum)
import Algebra.Properties.Monoid.Sum +-monoid as Sum
open import Polynomial.Vector semiring public

-- Coefficient k of a vector, zero beyond its length.
at : ∀ {n} → Vec Carrier n → ℕ → Carrier
at [] k = 0#
at (x ∷ xs) zero = x
at (x ∷ xs) (suc k) = at xs k

-- The contribution a_i b_(k-i) of index i to coefficient k.
term : ∀ {m n} → Vec Carrier m → Vec Carrier n → ℕ → Fin m → Carrier
term {n = n} a b k i = if (toℕ i <ᵇ suc k) ∧ (k ∸ toℕ i <ᵇ n)
  then lookup a i * at b (k ∸ toℕ i) else 0#

convolution : ∀ {m n} → Vec Carrier m → Vec Carrier n → ℕ → Carrier
convolution a b k = sum (term a b k)

-- The leading factor's contribution a b_k.
head-term : ∀ {n} → Carrier → Vec Carrier n → ℕ → Carrier
head-term {n} a b k = if k <ᵇ n then a * at b k else 0#

convolution-zero : ∀ {m n} a (as : Vec Carrier m) (bs : Vec Carrier n) →
  convolution (a ∷ as) bs 0 ≈ head-term a bs 0
convolution-zero {m} a as bs =
  trans (+-cong refl (Sum.sum-replicate-zero m)) (+-identityʳ (head-term a bs 0))

-- (a + X·as) * bs: coefficient k+1 is a b_(k+1) plus coefficient k of as * bs.
convolution-suc : ∀ {m n} a (as : Vec Carrier m) (bs : Vec Carrier n) k →
  convolution (a ∷ as) bs (suc k) ≈ head-term a bs (suc k) + convolution as bs k
convolution-suc a as bs k = refl

-- Horner evaluation of the first n entries of a coefficient family.
prefix : ℕ → (ℕ → Carrier) → Carrier → Carrier
prefix zero f x = 0#
prefix (suc n) f x = f zero + x * prefix n (λ k → f (suc k)) x

prefix-cong : ∀ n (f g : ℕ → Carrier) → (∀ k → f k ≈ g k) → ∀ x → prefix n f x ≈ prefix n g x
prefix-cong zero f g h x = refl
prefix-cong (suc n) f g h x =
  +-cong (h zero) (*-cong refl (prefix-cong n (λ k → f (suc k)) (λ k → g (suc k)) (λ k → h (suc k)) x))

prefix-zero : ∀ n x → prefix n (λ _ → 0#) x ≈ 0#
prefix-zero zero x = refl
prefix-zero (suc n) x = trans (+-cong refl (*-cong refl (prefix-zero n x)))
  (trans (+-cong refl (zeroʳ x)) (+-identityˡ 0#))

prefix-add : ∀ n (f g : ℕ → Carrier) x →
  prefix n (λ k → f k + g k) x ≈ prefix n f x + prefix n g x
prefix-add zero f g x = sym (+-identityˡ 0#)
prefix-add (suc n) f g x =
  trans (+-cong refl (*-cong refl (prefix-add n (λ k → f (suc k)) (λ k → g (suc k)) x)))
  (trans (+-cong refl (distribˡ x (prefix n (λ k → f (suc k)) x) (prefix n (λ k → g (suc k)) x)))
    (Add.interchange (f zero) (g zero) (x * prefix n (λ k → f (suc k)) x)
      (x * prefix n (λ k → g (suc k)) x)))

prefix-scale : ∀ n a (f : ℕ → Carrier) x → prefix n (λ k → a * f k) x ≈ a * prefix n f x
prefix-scale zero a f x = sym (zeroʳ a)
prefix-scale (suc n) a f x =
  trans (+-cong refl (*-cong refl (prefix-scale n a (λ k → f (suc k)) x)))
  (trans (+-cong refl (Mul.x∙yz≈y∙xz x a (prefix n (λ k → f (suc k)) x)))
    (sym (distribˡ a (f zero) (x * prefix n (λ k → f (suc k)) x))))

prefix-tabulate : ∀ n (f : ℕ → Carrier) x →
  eval (tabulate {n = n} (λ i → f (toℕ i))) x ≈ prefix n f x
prefix-tabulate zero f x = refl
prefix-tabulate (suc n) f x = +-cong refl (*-cong refl (prefix-tabulate n (λ k → f (suc k)) x))

-- Splitting a prefix at m shifts the second block by X^m.
prefix-split : ∀ m n (f : ℕ → Carrier) x →
  prefix (m +ℕ n) f x ≈ prefix m f x + (x ^ m) * prefix n (λ k → f (m +ℕ k)) x
prefix-split zero n f x = sym (trans (+-identityˡ (1# * prefix n f x)) (*-identityˡ (prefix n f x)))
prefix-split (suc m) n f x =
  trans (+-cong refl (*-cong refl (prefix-split m n (λ k → f (suc k)) x)))
  (trans (+-cong refl (distribˡ x (prefix m (λ k → f (suc k)) x)
    ((x ^ m) * prefix n (λ k → f (suc (m +ℕ k))) x)))
  (trans (sym (+-assoc (f zero) (x * prefix m (λ k → f (suc k)) x)
    (x * ((x ^ m) * prefix n (λ k → f (suc (m +ℕ k))) x))))
    (+-cong refl (sym (*-assoc x (x ^ m) (prefix n (λ k → f (suc (m +ℕ k))) x))))))

private
  head-prefix : ∀ {n} (bs : Vec Carrier n) a m x →
    prefix (n +ℕ m) (head-term a bs) x ≈ a * eval bs x
  head-prefix [] a m x = trans (prefix-zero m x) (sym (zeroʳ a))
  head-prefix (b ∷ bs) a m x =
    trans (+-cong refl (*-cong refl (head-prefix bs a m x)))
    (trans (+-cong refl (Mul.x∙yz≈y∙xz x a (eval bs x)))
      (sym (distribˡ a b (x * eval bs x))))

  head-prefix-suc : ∀ {n} (bs : Vec Carrier n) a m x →
    prefix (suc (n +ℕ m)) (head-term a bs) x ≈ a * eval bs x
  head-prefix-suc {n} bs a m x = E.subst (λ k → prefix k (head-term a bs) x ≈ a * eval bs x)
    (NP.+-suc n m) (head-prefix bs a (suc m) x)

-- Evaluation is multiplicative: the first n + m coefficients of the
-- product evaluate to the product of the values.
convolution-eval : ∀ {m n} (as : Vec Carrier m) (bs : Vec Carrier n) x →
  prefix (n +ℕ m) (convolution as bs) x ≈ eval as x * eval bs x
convolution-eval {zero} {n} [] bs x =
  trans (prefix-zero (n +ℕ zero) x) (sym (zeroˡ (eval bs x)))
convolution-eval {suc m} {n} (a ∷ as) bs x rewrite NP.+-suc n m =
  trans (+-cong (convolution-zero a as bs)
    (*-cong refl (prefix-cong (n +ℕ m)
      (λ k → convolution (a ∷ as) bs (suc k))
      (λ k → head-term a bs (suc k) + convolution as bs k)
      (convolution-suc a as bs) x)))
  (trans (+-cong refl (*-cong refl (prefix-add (n +ℕ m)
    (λ k → head-term a bs (suc k)) (convolution as bs) x)))
  (trans (+-cong refl (distribˡ x (prefix (n +ℕ m) (λ k → head-term a bs (suc k)) x)
    (prefix (n +ℕ m) (convolution as bs) x)))
  (trans (sym (+-assoc (head-term a bs zero)
    (x * prefix (n +ℕ m) (λ k → head-term a bs (suc k)) x)
    (x * prefix (n +ℕ m) (convolution as bs) x)))
  (trans (+-cong (head-prefix-suc bs a m x) (*-cong refl (convolution-eval as bs x)))
  (trans (+-cong refl (sym (*-assoc x (eval as x) (eval bs x))))
    (sym (distribʳ (eval bs x) a (x * eval as x))))))))

-- The low and high halves of the ordinary product of two length-n vectors.
low : ∀ {n} → Vec Carrier n → Vec Carrier n → Vec Carrier n
low a b = tabulate λ i → convolution a b (toℕ i)
high : ∀ {n} → Vec Carrier n → Vec Carrier n → Vec Carrier n
high {n} a b = tabulate λ i → convolution a b (toℕ i +ℕ n)

-- The low and high halves together are the ordinary product.
full-convolution-eval : ∀ {n} (a b : Vec Carrier n) x →
  eval (low a b ++ high a b) x ≈ eval a x * eval b x
full-convolution-eval {n} a b x =
  trans (eval-append (low a b) (high a b) x)
  (trans (+-cong (prefix-tabulate n (convolution a b) x)
    (*-cong refl (prefix-tabulate n (λ k → convolution a b (k +ℕ n)) x)))
  (trans (+-cong refl (*-cong refl
    (prefix-cong n (λ k → convolution a b (k +ℕ n)) (λ k → convolution a b (n +ℕ k))
      (λ k → reflexive (E.cong (convolution a b) (NP.+-comm k n))) x)))
  (trans (sym (prefix-split n n (convolution a b) x)) (convolution-eval a b x))))
