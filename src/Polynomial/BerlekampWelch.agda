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

open import Relation.Nullary.Decidable using (Dec)
-- If ring equality is decidable, identify the error list constructively.
module Construct (equal? : ∀ a b → Dec (a ≈ b)) where
  open import Relation.Nullary.Decidable using (yes; no)
  open import Data.Nat.Base using (zero; suc; _≤_; z≤n; s≤s)
  import Data.Nat.Properties as NP

  errors : ∀ {d} → Poly d → Claims → Claims
  errors p [] = []
  errors p ((x , y) ∷ cs) with equal? (eval p x) y
  ... | yes _ = errors p cs
  ... | no _ = (x , y) ∷ errors p cs

  error-count : ∀ {d} (p : Poly d) cs → length (errors p cs) ≤ length cs
  error-count p [] = z≤n
  error-count p ((x , y) ∷ cs) with equal? (eval p x) y
  ... | yes _ = NP.m≤n⇒m≤1+n (error-count p cs)
  ... | no _ = s≤s (error-count p cs)

  -- Every input claim is either correct or listed among the errors.
  coverage : ∀ {d} (p : Poly d) cs {q} → Any (λ q′ → q′ ≡ q) cs →
    (eval p (proj₁ q) ≈ Data.Product.Base.proj₂ q) ⊎ Any (λ q′ → proj₁ q′ ≡ proj₁ q) (errors p cs)
  coverage p ((x , y) ∷ cs) (here Eq.refl) with equal? (eval p x) y
  ... | yes agrees = inj₁ agrees
  ... | no _ = inj₂ (here Eq.refl)
  coverage p ((x , y) ∷ cs) (there h) with equal? (eval p x) y
  ... | yes _ = coverage p cs h
  ... | no _ with coverage p cs h
  ...   | inj₁ agrees = inj₁ agrees
  ...   | inj₂ bad = inj₂ (there bad)

  equations : ∀ {d} (p : Poly d) cs {q} → Any (λ q′ → q′ ≡ q) cs →
    eval (numerator p (errors p cs)) (proj₁ q) ≈ Data.Product.Base.proj₂ q * eval (locator (errors p cs)) (proj₁ q)
  equations p cs {q} member = certificate p (errors p cs) (proj₁ q) (Data.Product.Base.proj₂ q) (coverage p cs member)
