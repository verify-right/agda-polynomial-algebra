{-# OPTIONS --safe --cubical-compatible #-}
-- Negacyclic multiplication is a congruence and R-bilinear.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.NegacyclicLaws {c ℓ} (R : CommutativeRing c ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _<ᵇ_)
open import Data.Bool.Base using (true; false; _∧_)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as Fin
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
import Algebra.Properties.AbelianGroup +-abelianGroup as Group
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as Sum
import Algebra.Properties.Semiring.Sum semiring as SemiringSum
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mul
import Algebra.Properties.Ring ring as RingP
open import Polynomial.Negacyclic R nf nf-correct

private
  at-cong : ∀ {n} (a b : Poly n) → a ≈ᵖ b → ∀ k → at a k ≈ at b k
  at-cong [] [] h k = refl
  at-cong (x ∷ a) (y ∷ b) h zero = h Fin.zero
  at-cong (x ∷ a) (y ∷ b) h (suc k) = at-cong a b (λ i → h (Fin.suc i)) k

  at-add : ∀ {n} (a b : Poly n) k → at (add a b) k ≈ at a k + at b k
  at-add [] [] k = sym (+-identityˡ 0#)
  at-add (x ∷ a) (y ∷ b) zero = nf-correct (x + y)
  at-add (x ∷ a) (y ∷ b) (suc k) = at-add a b k

  term-add-left : ∀ {n} (a b c : Poly n) k (i : Fin n) →
    term (add a b) c k i ≈ term a c k i + term b c k i
  term-add-left {n} a b c k i with (toℕ i <ᵇ suc k) ∧ (k ∸ toℕ i <ᵇ n)
  ... | false = sym (+-identityˡ 0#)
  ... | true = trans (*-cong (add-at a b i) refl) (distribʳ _ (lookup a i) (lookup b i))

  term-add-right : ∀ {n} (a b c : Poly n) k (i : Fin n) →
    term a (add b c) k i ≈ term a b k i + term a c k i
  term-add-right {n} a b c k i with (toℕ i <ᵇ suc k) ∧ (k ∸ toℕ i <ᵇ n)
  ... | false = sym (+-identityˡ 0#)
  ... | true = trans (*-cong refl (at-add b c (k ∸ toℕ i))) (distribˡ (lookup a i) _ _)

  term-cong : ∀ {n} (a a′ b b′ : Poly n) k (i : Fin n) → a ≈ᵖ a′ → b ≈ᵖ b′ →
    term a b k i ≈ term a′ b′ k i
  term-cong {n} a a′ b b′ k i ha hb with (toℕ i <ᵇ suc k) ∧ (k ∸ toℕ i <ᵇ n)
  ... | false = refl
  ... | true = *-cong (ha i) (at-cong b b′ hb (k ∸ toℕ i))

  at-scale : ∀ {n} s (b : Poly n) k → at (scale s b) k ≈ s * at b k
  at-scale s [] k = sym (zeroʳ s)
  at-scale s (x ∷ b) zero = nf-correct (s * x)
  at-scale s (x ∷ b) (suc k) = at-scale s b k

  term-scale-right : ∀ {n} s (a b : Poly n) k (i : Fin n) →
    term a (scale s b) k i ≈ s * term a b k i
  term-scale-right {n} s a b k i with (toℕ i <ᵇ suc k) ∧ (k ∸ toℕ i <ᵇ n)
  ... | false = sym (zeroʳ s)
  ... | true = trans (*-cong refl (at-scale s b (k ∸ toℕ i))) (Mul.x∙yz≈y∙xz (lookup a i) s _)

  -- (x + y) − (z + w) = (x − z) + (y − w)
  regroup : ∀ x y z w → (x + y) - (z + w) ≈ (x - z) + (y - w)
  regroup x y z w = trans (+-cong refl (sym (Group.⁻¹-∙-comm z w))) (Add.interchange x y (- z) (- w))

convolution-add-left : ∀ {n} (a b c : Poly n) k →
  convolution (add a b) c k ≈ convolution a c k + convolution b c k
convolution-add-left a b c k =
  trans (Sum.sum-cong-≋ (term-add-left a b c k)) (Sum.∑-distrib-+ (term a c k) (term b c k))

convolution-add-right : ∀ {n} (a b c : Poly n) k →
  convolution a (add b c) k ≈ convolution a b k + convolution a c k
convolution-add-right a b c k =
  trans (Sum.sum-cong-≋ (term-add-right a b c k)) (Sum.∑-distrib-+ (term a b k) (term a c k))

convolution-cong : ∀ {n} (a a′ b b′ : Poly n) k → a ≈ᵖ a′ → b ≈ᵖ b′ →
  convolution a b k ≈ convolution a′ b′ k
convolution-cong a a′ b b′ k ha hb = Sum.sum-cong-≋ (λ i → term-cong a a′ b b′ k i ha hb)

convolution-scale-right : ∀ {n} s (a b : Poly n) k →
  convolution a (scale s b) k ≈ s * convolution a b k
convolution-scale-right s a b k =
  trans (Sum.sum-cong-≋ (term-scale-right s a b k)) (sym (SemiringSum.*-distribˡ-sum s (term a b k)))

mul-add-left : ∀ {n} (a b c : Poly n) → mul (add a b) c ≈ᵖ add (mul a c) (mul b c)
mul-add-left {n} a b c i = trans (mul-coefficient (add a b) c i)
  (trans (+-cong (convolution-add-left a b c _) (-‿cong (convolution-add-left a b c _)))
  (trans (regroup _ _ _ _)
  (trans (+-cong (sym (mul-coefficient a c i)) (sym (mul-coefficient b c i)))
    (sym (add-at (mul a c) (mul b c) i)))))

mul-add-right : ∀ {n} (a b c : Poly n) → mul a (add b c) ≈ᵖ add (mul a b) (mul a c)
mul-add-right {n} a b c i = trans (mul-coefficient a (add b c) i)
  (trans (+-cong (convolution-add-right a b c _) (-‿cong (convolution-add-right a b c _)))
  (trans (regroup _ _ _ _)
  (trans (+-cong (sym (mul-coefficient a b i)) (sym (mul-coefficient a c i)))
    (sym (add-at (mul a b) (mul a c) i)))))

mul-cong : ∀ {n} (a a′ b b′ : Poly n) → a ≈ᵖ a′ → b ≈ᵖ b′ → mul a b ≈ᵖ mul a′ b′
mul-cong a a′ b b′ ha hb i = trans (mul-coefficient a b i)
  (trans (+-cong (convolution-cong a a′ b b′ _ ha hb) (-‿cong (convolution-cong a a′ b b′ _ ha hb)))
    (sym (mul-coefficient a′ b′ i)))

-- Normalizing the factors first does not change the product.
mul-normalize : ∀ {n} (a b : Poly n) → mul (normalize a) (normalize b) ≈ᵖ mul a b
mul-normalize a b = mul-cong (normalize a) a (normalize b) b (normalize-at a) (normalize-at b)

mul-scale-right : ∀ {n} s (a b : Poly n) → mul a (scale s b) ≈ᵖ scale s (mul a b)
mul-scale-right s a b i = trans (mul-coefficient a (scale s b) i)
  (trans (+-cong (convolution-scale-right s a b _) (-‿cong (convolution-scale-right s a b _)))
  (trans (+-cong refl (RingP.-‿distribʳ-* s _))
  (trans (sym (distribˡ s _ _))
  (trans (*-cong refl (sym (mul-coefficient a b i))) (sym (scale-at s (mul a b) i))))))
