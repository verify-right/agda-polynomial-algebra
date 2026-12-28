{-# OPTIONS --safe --without-K #-}
-- Evaluation commutes with ring homomorphisms.
--
-- For a ring homomorphism φ : R → S, a list polynomial p over R and x : R,
--     φ (eval p x) ≈ eval (mapP φ p) (φ x)                       (`eval-natural`),
-- by induction on p (Horner's rule). Together with `Polynomial.ListEval.evalφ` this gives
--     evalφ p y ≈ eval (mapP φ p) y   for every y : S             (`evalφ≈eval-map`),
-- so evaluation along φ is evaluation of the coefficientwise image.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Chapter IV, Prop. 1.1 (the universal property of R[X]).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Arithmetic.EvalNaturality {c₁ ℓ₁ c₂ ℓ₂} (R : CommutativeRing c₁ ℓ₁) (S : CommutativeRing c₂ ℓ₂)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) φ) where

open import Data.List.Base using (List; []; _∷_)
import Polynomial.ListRing R as PR
import Polynomial.ListRing S as PS
import Polynomial.Map R S φ hom as M
import Polynomial.ListEval R S φ hom as LE
module R = CommutativeRing R
module S = CommutativeRing S
module H = IsRingHomomorphism hom

eval-natural : ∀ (p : PR.Poly) (x : R.Carrier) → φ (PR.eval p x) S.≈ PS.eval (M.mapP p) (φ x)
eval-natural [] x = H.0#-homo
eval-natural (a ∷ p) x =
  S.trans (H.+-homo a (x R.* PR.eval p x))
    (S.+-cong S.refl (S.trans (H.*-homo x (PR.eval p x)) (S.*-cong S.refl (eval-natural p x))))

evalφ≈eval-map : ∀ (p : PR.Poly) (y : S.Carrier) → LE.evalφ p y S.≈ PS.eval (M.mapP p) y
evalφ≈eval-map [] y = S.refl
evalφ≈eval-map (a ∷ p) y = S.+-cong S.refl (S.*-cong S.refl (evalφ≈eval-map p y))
