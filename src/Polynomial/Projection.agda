{-# OPTIONS --safe --cubical-compatible #-}
-- Change of coefficients along a ring homomorphism φ : R → S commutes
-- with negacyclic multiplication. Composed with evaluation at a root of
-- X^n + 1 in S, it gives a multiplicative map R[X]/(X^n+1) → S.
-- φ need not preserve 1.
open import Algebra.Bundles using (CommutativeRing; Ring)
open import Algebra.Morphism.Structures using (IsRingWithoutOneHomomorphism)
module Polynomial.Projection {c₁ ℓ₁ c₂ ℓ₂}
  (R : CommutativeRing c₁ ℓ₁) (S : CommutativeRing c₂ ℓ₂)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ a → CommutativeRing._≈_ R (nf a) a)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingWithoutOneHomomorphism
    (Ring.rawRingWithoutOne (CommutativeRing.ring R)) (Ring.rawRingWithoutOne (CommutativeRing.ring S)) φ) where

private module B = CommutativeRing R
open CommutativeRing S
open IsRingWithoutOneHomomorphism hom
open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _<ᵇ_) renaming (_+_ to _+ℕ_)
open import Data.Bool.Base using (true; false; _∧_)
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
open import Data.Vec.Properties using (lookup-map; lookup∘tabulate)
import Relation.Binary.PropositionalEquality as E
import Algebra.Properties.Monoid.Sum +-monoid as Sum
import Polynomial.Negacyclic R nf nf-correct as P
import Polynomial.Negacyclic S (λ x → x) (λ x → refl) as T

private
  ≡⇒≈ : ∀ {a b} → a E.≡ b → a ≈ b
  ≡⇒≈ E.refl = refl

  sum-map : ∀ n (f : Fin n → B.Carrier) → φ (P.sum f) ≈ T.sum (λ i → φ (f i))
  sum-map zero f = 0#-homo
  sum-map (suc n) f = trans (+-homo (f F.zero) (P.sum (λ i → f (F.suc i))))
    (+-cong refl (sum-map n (λ i → f (F.suc i))))

  at-map : ∀ {n} (bs : Vec B.Carrier n) k → φ (P.at bs k) ≈ T.at (V.map φ bs) k
  at-map [] k = 0#-homo
  at-map (b ∷ bs) zero = refl
  at-map (b ∷ bs) (suc k) = at-map bs k

  term-map : ∀ {n} (a b : Vec B.Carrier n) k (i : Fin n) →
    φ (P.term a b k i) ≈ T.term (V.map φ a) (V.map φ b) k i
  term-map {n} a b k i with (toℕ i <ᵇ suc k) ∧ (k ∸ toℕ i <ᵇ n)
  ... | false = 0#-homo
  ... | true = trans (*-homo (lookup a i) (P.at b (k ∸ toℕ i)))
    (*-cong (sym (≡⇒≈ (lookup-map i φ a))) (at-map b (k ∸ toℕ i)))

-- The ordinary product commutes with change of coefficients.
convolution-map : ∀ {n} (a b : Vec B.Carrier n) k →
  φ (P.convolution a b k) ≈ T.convolution (V.map φ a) (V.map φ b) k
convolution-map {n} a b k = trans (sum-map n (P.term a b k)) (Sum.sum-cong-≋ (term-map a b k))

-- So does the negacyclic product.
map-mul : ∀ {n} (a b : P.Poly n) → V.map φ (P.mul a b) T.≈ᵖ T.mul (V.map φ a) (V.map φ b)
map-mul {n} a b i = trans (≡⇒≈ (lookup-map i φ (P.mul a b)))
  (trans (⟦⟧-cong (P.mul-coefficient a b i))
  (trans (+-homo lo (B.- hi))
  (trans (+-cong (convolution-map a b k) (trans (⁻¹-homo hi) (-‿cong (convolution-map a b (k +ℕ n)))))
    (sym (T.mul-coefficient (V.map φ a) (V.map φ b) i)))))
  where
  k = toℕ i
  lo = P.convolution a b k
  hi = P.convolution a b (k +ℕ n)

-- Change coefficients, then evaluate in S.
project : ∀ {n} → P.Poly n → Carrier → Carrier
project p = T.eval (V.map φ p)

project-product : ∀ {n} (a b : P.Poly n) x → x T.^ n ≈ - 1# →
  project (P.mul a b) x ≈ project a x * project b x
project-product a b x root = trans
  (T.eval-cong (V.map φ (P.mul a b)) (T.mul (V.map φ a) (V.map φ b)) (map-mul a b) x)
  (T.negacyclic-mul-eval (V.map φ a) (V.map φ b) x root)

-- The halves of the ordinary product commute with change of coefficients.
low-map : ∀ {n} (a b : P.Poly n) → V.map φ (P.low a b) T.≈ᵖ T.low (V.map φ a) (V.map φ b)
low-map a b i = trans (≡⇒≈ (lookup-map i φ (P.low a b)))
  (trans (⟦⟧-cong (B.reflexive (lookup∘tabulate _ i)))
  (trans (convolution-map a b (toℕ i)) (sym (≡⇒≈ (lookup∘tabulate _ i)))))

high-map : ∀ {n} (a b : P.Poly n) → V.map φ (P.high a b) T.≈ᵖ T.high (V.map φ a) (V.map φ b)
high-map {n} a b i = trans (≡⇒≈ (lookup-map i φ (P.high a b)))
  (trans (⟦⟧-cong (B.reflexive (lookup∘tabulate _ i)))
  (trans (convolution-map a b (toℕ i +ℕ n)) (sym (≡⇒≈ (lookup∘tabulate _ i)))))

-- Evaluating both mapped halves at x gives the product of the mapped factors.
split-map-eval : ∀ {n} (a b : P.Poly n) x →
  T.eval (V.map φ (P.low a b) V.++ V.map φ (P.high a b)) x ≈ T.eval (V.map φ a) x * T.eval (V.map φ b) x
split-map-eval a b x = trans (T.eval-append (V.map φ (P.low a b)) (V.map φ (P.high a b)) x)
  (trans (+-cong (T.eval-cong (V.map φ (P.low a b)) (T.low (V.map φ a) (V.map φ b)) (low-map a b) x)
    (*-cong refl (T.eval-cong (V.map φ (P.high a b)) (T.high (V.map φ a) (V.map φ b)) (high-map a b) x)))
  (trans (sym (T.eval-append (T.low (V.map φ a) (V.map φ b)) (T.high (V.map φ a) (V.map φ b)) x))
    (T.full-convolution-eval (V.map φ a) (V.map φ b) x)))
