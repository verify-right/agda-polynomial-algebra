{-# OPTIONS --safe --cubical-compatible #-}
-- Evaluation is linear in coefficient vectors over a commutative semiring:
-- `eval-combine` for two vectors, `Finite.eval-lincomb` for Σᵢ cᵢ·pᵢ.
open import Algebra.Bundles using (CommutativeSemiring)
module Polynomial.LinearCombination {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Polynomial.Vector semiring using (eval)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mul

combine : ∀ {n} → Carrier → Vec Carrier n → Vec Carrier n → Vec Carrier n
combine t = zipWith (λ a b → a + t * b)

eval-combine : ∀ {n} t (as bs : Vec Carrier n) x →
  eval (combine t as bs) x ≈ eval as x + t * eval bs x
eval-combine t [] [] x = sym (trans (+-cong refl (zeroʳ t)) (+-identityʳ 0#))
eval-combine t (a ∷ as) (b ∷ bs) x =
  trans (+-cong refl (*-cong refl (eval-combine t as bs x)))
  (trans (+-cong refl (distribˡ x (eval as x) (t * eval bs x)))
  (trans (Add.interchange a (t * b) (x * eval as x) (x * (t * eval bs x)))
    (+-cong refl (trans (+-cong refl (Mul.x∙yz≈y∙xz x t (eval bs x)))
      (sym (distribˡ t b (x * eval bs x)))))))

-- Σᵢ cᵢ·pᵢ for finitely many coefficient vectors, and its evaluation.
module Finite where
  open import Data.Nat.Base using (ℕ; zero; suc)
  open import Data.Fin.Base as F using (Fin)
  open import Data.Vec.Base using (lookup; tabulate; tail)
  import Data.Vec.Properties as VecP
  open import Relation.Binary.PropositionalEquality as P using (_≡_)
  open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; sum-cong-≗; ∑-distrib-+)
  open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
  open import Polynomial.Vector semiring using (eval-cong)

  lincomb : ∀ {n k} → (Fin n → Carrier) → (Fin n → Vec Carrier k) → Vec Carrier k
  lincomb c p = tabulate (λ l → sum (λ i → c i * lookup (p i) l))

  eval-lincomb : ∀ {n k} c (p : Fin n → Vec Carrier k) x → eval (lincomb c p) x ≈ sum (λ i → c i * eval (p i) x)
  eval-lincomb {n} {zero} c p x = sym (trans (sum-cong-≋ (λ i → *-cong refl (empty (p i)))) (trans (sym (*-distribʳ-sum 0# c)) (zeroʳ _)))
    where
    empty : (v : Vec Carrier 0) → eval v x ≈ 0#
    empty [] = refl
  eval-lincomb {n} {suc k} c p x =
    trans (+-cong refl (*-cong refl (trans (eval-cong (tabulate (λ l → sum (λ i → c i * lookup (p i) (F.suc l)))) (lincomb c (λ i → tail (p i))) shift x)
      (eval-lincomb c (λ i → tail (p i)) x))))
    (trans (+-cong refl (*-distribˡ-sum x (λ i → c i * eval (tail (p i)) x)))
    (trans (sym (∑-distrib-+ (λ i → c i * lookup (p i) F.zero) (λ i → x * (c i * eval (tail (p i)) x))))
      (sum-cong-≋ (λ i → trans (+-cong refl (Mul.x∙yz≈y∙xz x (c i) _)) (trans (sym (distribˡ (c i) _ _)) (*-cong refl (sym (head-tail (p i)))))))))
    where
    head-tail : (v : Vec Carrier (suc k)) → eval v x ≈ lookup v F.zero + x * eval (tail v) x
    head-tail (a ∷ v) = refl
    lookup-tail : (v : Vec Carrier (suc k)) (l : Fin k) → lookup v (F.suc l) ≡ lookup (tail v) l
    lookup-tail (a ∷ v) l = P.refl
    shift : ∀ l → lookup (tabulate (λ l → sum (λ i → c i * lookup (p i) (F.suc l)))) l ≈ lookup (lincomb c (λ i → tail (p i))) l
    shift l = reflexive (P.trans (VecP.lookup∘tabulate _ l)
      (P.trans (sum-cong-≗ (λ i → P.cong (c i *_) (lookup-tail (p i) l))) (P.sym (VecP.lookup∘tabulate _ l))))
