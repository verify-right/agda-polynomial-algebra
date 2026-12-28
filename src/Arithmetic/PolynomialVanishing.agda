{-# OPTIONS --safe --without-K #-}
-- A polynomial over ℤ that vanishes at every integer has all coefficients zero.
--
-- A polynomial of degree < n is its coefficient vector c : Vec ℤ n, evaluated by Horner's rule
-- (`evalV` of `Arithmetic.DividedDifference`). Result (`vanishing-coefficients`): if evalV c t = 0
-- for every t ∈ ℤ, then c = (0,…,0). (Only the n values t = 0,…,n−1 are used, see `top-vanishes`.)
-- Proof, by induction on n:
--   * at the nodes 0,…,n−1 the cleared divided difference gives V(0,…,n−1)·c_top = 0
--     (`Arithmetic.DividedDifference.cleared-divided-difference`), where V is the Vandermonde product;
--   * V(0,…,n−1) is a product of nonzero integers (`V-nonzero`), and ℤ has no zero divisors, so c_top = 0;
--   * dropping the zero top coefficient leaves a polynomial with n−1 coefficients that still
--     vanishes (`evalV-snoc0`).
-- Over ℤ no factorial or node difference needs to be inverted: this is the "no characteristic issue"
-- used by `Tensor.InvariantKernel`.
-- Reference: Lang, Algebra, rev. 3rd ed., Ch. IV Thm 1.4 (a polynomial of degree n over an integral
-- domain has at most n roots); here in the division-free coefficient form.
module Arithmetic.PolynomialVanishing where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; map; replicate; lookup; initLast; removeAt)
open import Data.Integer.Base as ZB using (ℤ; +_; _-_)
import Data.Integer.Properties as Z
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_; ∃₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
private module R = CommutativeRing Z.+-*-commutativeRing
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum-cong-≋; sum-replicate-zero)
  renaming (sum to Σ)
open import Arithmetic.DividedDifference Z.+-*-commutativeRing
  using (evalV; V; prodV; top; top-snoc; evalV-snoc0; cleared-divided-difference; sgn)
  renaming (E to Ediv)

-- the nodes 0,1,…,n−1 (in the order n−1,…,0)
nodes : ∀ n → Vec ℤ n
nodes zero = []
nodes (suc n) = + n ∷ nodes n

-- every factor (k − b) with k < m ≤ b is nonzero
prod-nonzero : ∀ m b → m ≤ b → ¬ prodV (map (_- + b) (nodes m)) ≡ + 0
prod-nonzero zero b le ()
prod-nonzero (suc m) b le z with Z.i*j≡0⇒i≡0∨j≡0 _ z
... | inj₁ e = NP.1+n≰n (NP.≤-trans le (NP.≤-reflexive (sym (Z.+-injective (Z.i-j≡0⇒i≡j _ _ e)))))
... | inj₂ e = prod-nonzero m b (NP.≤-trans (NP.n≤1+n m) le) e

V-nonzero : ∀ n → ¬ V (nodes n) ≡ + 0
V-nonzero zero ()
V-nonzero (suc n) z with Z.i*j≡0⇒i≡0∨j≡0 _ z
... | inj₁ e = V-nonzero n e
... | inj₂ e = prod-nonzero n n NP.≤-refl e

-- a function vanishing everywhere has zero divided difference
Ediv-zero : ∀ h (t : Vec ℤ (suc h)) (f : ℤ → ℤ) → (∀ y → f y ≡ + 0) → Ediv t f ≡ + 0
Ediv-zero h t f z = trans (sum-cong-≋ term-zero) (sum-replicate-zero (suc h))
  where
  term-zero : ∀ l → sgn h l ZB.* (f (lookup t l) ZB.* V (removeAt t l)) ≡ + 0
  term-zero l = trans (cong (λ r → sgn h l ZB.* (r ZB.* V (removeAt t l))) (z (lookup t l)))
    (trans (cong (sgn h l ZB.*_) (Z.*-zeroˡ (V (removeAt t l)))) (Z.*-zeroʳ (sgn h l)))

-- the top coefficient of a polynomial with suc h coefficients, vanishing on ℤ, is zero
top-vanishes : ∀ h (c : Vec ℤ (suc h)) → (∀ t → evalV c t ≡ + 0) → top c ≡ + 0
top-vanishes h c ev with Z.i*j≡0⇒i≡0∨j≡0 (V (nodes (suc h))) (trans (sym (cleared-divided-difference h (nodes (suc h)) c)) (Ediv-zero h (nodes (suc h)) (evalV c) ev))
... | inj₁ v = ⊥-elim (V-nonzero (suc h) v)
... | inj₂ t = t

replicate-snoc : ∀ n (x : ℤ) → replicate (suc n) x ≡ replicate n x ∷ʳ x
replicate-snoc zero x = refl
replicate-snoc (suc n) x = cong (x ∷_) (replicate-snoc n x)

vanishing-coefficients : ∀ n (c : Vec ℤ n) → (∀ t → evalV c t ≡ + 0) → c ≡ replicate n (+ 0)
vanishing-coefficients zero [] ev = refl
vanishing-coefficients (suc n) c ev with initLast c
... | ys , y , refl = trans (cong₂ _∷ʳ_ ih y0) (sym (replicate-snoc n (+ 0)))
  where
  y0 : y ≡ + 0
  y0 = trans (sym (top-snoc ys y)) (top-vanishes n (ys ∷ʳ y) ev)
  ih : ys ≡ replicate n (+ 0)
  ih = vanishing-coefficients n ys (λ t → trans (sym (evalV-snoc0 ys t)) (trans (cong (λ r → evalV (ys ∷ʳ r) t) (sym y0)) (ev t)))
