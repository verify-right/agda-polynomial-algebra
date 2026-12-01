{-# OPTIONS --safe --cubical-compatible #-}
-- Arithmetic in R[X]/(X^n + 1) on coefficient vectors of length n.
-- nf is an executable normal form for coefficients (for example reduction
-- modulo q on ℕ representatives); nf-correct says it does not change the
-- ring element. The identity function with reflexivity is always valid.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Negacyclic {c ℓ} (R : CommutativeRing c ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Vec.Base as V using (Vec; []; _∷_; _++_; lookup; tabulate; zipWith; replicate)
open import Data.Vec.Properties using (lookup∘tabulate; lookup-zipWith; lookup-replicate; lookup-map)
import Relation.Binary.PropositionalEquality as E
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
import Algebra.Properties.AbelianGroup +-abelianGroup as Group
import Algebra.Properties.Ring ring as RingP
open import Polynomial.Convolution R public

Poly : ℕ → Set c
Poly n = Vec Carrier n

private
  ≡⇒≈ : ∀ {a b} → a E.≡ b → a ≈ b
  ≡⇒≈ E.refl = refl

------------------------------------------------------------------------
-- The additive group and the scalar action, coefficientwise

normalize : ∀ {n} → Poly n → Poly n
normalize = V.map nf
add : ∀ {n} → Poly n → Poly n → Poly n
add = zipWith (λ a b → nf (a + b))
scale : ∀ {n} → Carrier → Poly n → Poly n
scale s = V.map (λ x → nf (s * x))
zeroP : (n : ℕ) → Poly n
zeroP n = replicate n 0#
negate : ∀ {n} → Poly n → Poly n
negate = V.map (λ x → nf (- x))

add-at : ∀ {n} (a b : Poly n) i → lookup (add a b) i ≈ lookup a i + lookup b i
add-at a b i = trans (≡⇒≈ (lookup-zipWith _ i a b)) (nf-correct _)
scale-at : ∀ {n} s (a : Poly n) i → lookup (scale s a) i ≈ s * lookup a i
scale-at s a i = trans (≡⇒≈ (lookup-map i _ a)) (nf-correct _)
normalize-at : ∀ {n} (a : Poly n) i → lookup (normalize a) i ≈ lookup a i
normalize-at a i = trans (≡⇒≈ (lookup-map i nf a)) (nf-correct _)
negate-at : ∀ {n} (a : Poly n) i → lookup (negate a) i ≈ - lookup a i
negate-at a i = trans (≡⇒≈ (lookup-map i _ a)) (nf-correct _)
zero-at : ∀ {n} (i : Fin n) → lookup (zeroP n) i ≈ 0#
zero-at i = ≡⇒≈ (lookup-replicate i 0#)

add-identity : ∀ {n} (a : Poly n) → add a (zeroP n) ≈ᵖ a
add-identity a i = trans (add-at a (zeroP _) i)
  (trans (+-cong refl (zero-at i)) (+-identityʳ (lookup a i)))
add-inverse : ∀ {n} (a : Poly n) → add a (negate a) ≈ᵖ zeroP n
add-inverse a i = trans (add-at a (negate a) i)
  (trans (+-cong refl (negate-at a i))
    (trans (-‿inverseʳ (lookup a i)) (sym (zero-at i))))
add-comm : ∀ {n} (a b : Poly n) → add a b ≈ᵖ add b a
add-comm a b i = trans (add-at a b i)
  (trans (+-comm (lookup a i) (lookup b i)) (sym (add-at b a i)))
add-assoc : ∀ {n} (a b c : Poly n) → add (add a b) c ≈ᵖ add a (add b c)
add-assoc a b c i = trans (add-at (add a b) c i)
  (trans (+-cong (add-at a b i) refl)
    (trans (+-assoc (lookup a i) (lookup b i) (lookup c i))
      (trans (+-cong refl (sym (add-at b c i))) (sym (add-at a (add b c) i)))))
scale-add : ∀ {n} s (a b : Poly n) → scale s (add a b) ≈ᵖ add (scale s a) (scale s b)
scale-add s a b i = trans (scale-at s (add a b) i)
  (trans (*-cong refl (add-at a b i))
    (trans (distribˡ s (lookup a i) (lookup b i))
      (trans (+-cong (sym (scale-at s a i)) (sym (scale-at s b i)))
        (sym (add-at (scale s a) (scale s b) i)))))
scale-one : ∀ {n} (a : Poly n) → scale 1# a ≈ᵖ a
scale-one a i = trans (scale-at 1# a i) (*-identityˡ (lookup a i))
scale-assoc : ∀ {n} s t (a : Poly n) → scale s (scale t a) ≈ᵖ scale (s * t) a
scale-assoc s t a i = trans (scale-at s (scale t a) i)
  (trans (*-cong refl (scale-at t a i))
    (trans (sym (*-assoc s t (lookup a i))) (sym (scale-at (s * t) a i))))

------------------------------------------------------------------------
-- Multiplication: ordinary product, then X^n = -1

-- Coefficient i of the product is c_i - c_(i+n), where c is the ordinary product.
coefficient : ∀ {n} → Poly n → Poly n → Fin n → Carrier
coefficient {n} a b i = convolution a b (toℕ i) + (- convolution a b (toℕ i +ℕ n))

mul : ∀ {n} → Poly n → Poly n → Poly n
mul a b = tabulate (λ i → nf (coefficient a b i))

mul-coefficient : ∀ {n} (a b : Poly n) i → lookup (mul a b) i ≈ coefficient a b i
mul-coefficient a b i = trans (≡⇒≈ (lookup∘tabulate _ i)) (nf-correct _)

-- The low and high halves of the ordinary product.
low : ∀ {n} → Poly n → Poly n → Poly n
low a b = tabulate λ i → convolution a b (toℕ i)
high : ∀ {n} → Poly n → Poly n → Poly n
high {n} a b = tabulate λ i → convolution a b (toℕ i +ℕ n)

-- Folding a high half onto a low half with X^n = -1.
reduce : ∀ {n} → Poly n → Poly n → Poly n
reduce = zipWith (λ a b → nf (a + (- b)))

eval-reduce : ∀ {n} (as bs : Poly n) x → eval (reduce as bs) x ≈ eval as x + (- eval bs x)
eval-reduce [] [] x = sym (trans (+-cong refl Group.ε⁻¹≈ε) (+-identityʳ 0#))
eval-reduce (a ∷ as) (b ∷ bs) x =
  trans (+-cong (nf-correct (a + (- b))) (*-cong refl (eval-reduce as bs x)))
  (trans (+-cong refl (distribˡ x (eval as x) (- eval bs x)))
  (trans (+-cong refl (+-cong refl (sym (RingP.-‿distribʳ-* x (eval bs x)))))
  (trans (Add.interchange a (- b) (x * eval as x) (- (x * eval bs x)))
    (+-cong refl (Group.⁻¹-∙-comm b (x * eval bs x))))))

-- At a root of X^n + 1, folding does not change the value.
eval-negacyclic : ∀ {n} (as bs : Poly n) x → x ^ n ≈ - 1# →
  eval (reduce as bs) x ≈ eval (as ++ bs) x
eval-negacyclic as bs x root =
  trans (eval-reduce as bs x)
    (trans (+-cong refl (sym (trans (*-cong root refl) (RingP.-1*x≈-x (eval bs x)))))
      (sym (eval-append as bs x)))

mul-is-reduction : ∀ {n} (a b : Poly n) → mul a b ≈ᵖ reduce (low a b) (high a b)
mul-is-reduction a b i = trans (mul-coefficient a b i)
  (sym (trans (trans (≡⇒≈ (lookup-zipWith _ i (low a b) (high a b))) (nf-correct _))
    (+-cong (≡⇒≈ (lookup∘tabulate _ i)) (-‿cong (≡⇒≈ (lookup∘tabulate _ i))))))

-- The low and high halves together are the ordinary product.
full-convolution-eval : ∀ {n} (a b : Poly n) x →
  eval (low a b ++ high a b) x ≈ eval a x * eval b x
full-convolution-eval {n} a b x =
  trans (eval-append (low a b) (high a b) x)
  (trans (+-cong (prefix-tabulate n (convolution a b) x)
    (*-cong refl (prefix-tabulate n (λ k → convolution a b (k +ℕ n)) x)))
  (trans (+-cong refl (*-cong refl
    (prefix-cong n (λ k → convolution a b (k +ℕ n)) (λ k → convolution a b (n +ℕ k))
      (λ k → ≡⇒≈ (E.cong (convolution a b) (NP.+-comm k n))) x)))
  (trans (sym (prefix-split n n (convolution a b) x)) (convolution-eval a b x))))

-- Evaluation at a root of X^n + 1 is multiplicative on R[X]/(X^n + 1).
negacyclic-mul-eval : ∀ {n} (a b : Poly n) x → x ^ n ≈ - 1# →
  eval (mul a b) x ≈ eval a x * eval b x
negacyclic-mul-eval a b x root =
  trans (eval-cong (mul a b) (reduce (low a b) (high a b)) (mul-is-reduction a b) x)
    (trans (eval-negacyclic (low a b) (high a b) x root) (full-convolution-eval a b x))
