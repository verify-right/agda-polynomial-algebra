{-# OPTIONS --safe --cubical-compatible #-}
-- Existence of the error-locator equations in Welch–Berlekamp decoding.
-- See Stanford CS250, Lecture 5, §1:
-- https://web.stanford.edu/class/archive/cs/cs250/cs250.1224/lectureNotes/Lecture5-compressed.pdf
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.BerlekampWelch {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
import Data.Nat.Base as N
open import Data.List.Base using ([]; _∷_; length)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Polynomial.DenseLaws R
open import Polynomial.BatchEvaluation R using (Claims; vanishing; vanishing-root)
open import Polynomial.BatchPolynomials R using (Aᴾ; A-eval; linear)

-- A list of bad claims supplies its error-locator polynomial.
locator : (errors : Claims) → Poly (length errors)
locator = Aᴾ

numerator : ∀ {d} → Poly d → (errors : Claims) → Poly (d N.+ length errors)
numerator p errors = mulP p (locator errors)

-- The locator vanishes at each listed error position.
locator-root : ∀ (errors : Claims) {x} → Any (λ q → proj₁ q ≡ x) errors → eval (locator errors) x ≈ 0#
locator-root [] ()
locator-root ((a , b) ∷ errors) (here Eq.refl) = trans (A-eval ((a , b) ∷ errors) a) (vanishing-root ((a , b) ∷ errors) (here Eq.refl))
locator-root ((a , b) ∷ errors) {x} (there h) = trans (mul-eval (linear a) (Aᴾ errors) x) (trans (*-cong refl (locator-root errors h)) (zeroʳ _))

-- At an agreeing point the equation follows by congruence; at a listed
-- error position both sides vanish. The degrees are built into the types.
certificate : ∀ {d} (p : Poly d) (errors : Claims) x y →
  (eval p x ≈ y) ⊎ Any (λ q → proj₁ q ≡ x) errors →
  eval (numerator p errors) x ≈ y * eval (locator errors) x
certificate p errors x y (inj₁ agrees) = trans (mul-eval p (locator errors) x) (*-cong agrees refl)
certificate p errors x y (inj₂ error) = trans (mul-eval p (locator errors) x)
  (trans (trans (*-cong refl (locator-root errors error)) (zeroʳ _))
    (sym (trans (*-cong refl (locator-root errors error)) (zeroʳ y))))
