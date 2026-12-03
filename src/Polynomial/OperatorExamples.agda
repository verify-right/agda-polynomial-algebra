{-# OPTIONS --safe --cubical-compatible #-}
-- Executable examples over the integers: products in R[X]/(X^3 - t),
-- multiplication by X, nilpotency in R[X]/(X^3), preimages under X^k,
-- the telescoping identity for a^k w - w b^k, and the hypothesis of
-- homogenise for one choice of roots. Each is checked by refl.
module Polynomial.OperatorExamples where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing; +-*-ring)
open import Data.Vec.Base using (Vec; []; _∷_; tail)
open import Data.Product.Base using (proj₁; _,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing; Ring)
import Algebra.Module.Construct.TensorUnit as TensorUnit
import Polynomial.Twisted
import Polynomial.Shift
import Polynomial.Truncated
import Polynomial.Perturbation
import Polynomial.Homogeneous
open import Data.Nat.Base using (ℕ)

module Tw = Polynomial.Twisted +-*-commutativeRing (λ x → x) (λ x → refl)
module Sh = Polynomial.Shift (CommutativeRing.commutativeSemiring +-*-commutativeRing) (λ x → x) (λ x → refl)
module Tr = Polynomial.Truncated (CommutativeRing.semiring +-*-commutativeRing)

-- a = 1 + X, b = 1 + X².
a b : Vec ℤ 3
a = + 1 ∷ + 1 ∷ + 0 ∷ []
b = + 1 ∷ + 0 ∷ + 1 ∷ []

-- ab = 1 + X + X² + X³. Modulo X³ - 1, X³ = 1; modulo X³ + 1, X³ = -1;
-- modulo X³, X³ = 0.
cyclic : Tw.mul (+ 1) a b ≡ + 2 ∷ + 1 ∷ + 1 ∷ []
cyclic = refl

negacyclic : Tw.mul -[1+ 0 ] a b ≡ + 0 ∷ + 1 ∷ + 1 ∷ []
negacyclic = refl

truncated : Tw.mul (+ 0) a b ≡ + 1 ∷ + 1 ∷ + 1 ∷ []
truncated = refl

-- X·(1 + 2X + 3X²) is a rotation modulo X³ - 1 and a shift modulo X³.
v : Vec ℤ 3
v = + 1 ∷ + 2 ∷ + 3 ∷ []

rotate : Sh.shift (+ 1) v ≡ + 3 ∷ + 1 ∷ + 2 ∷ []
rotate = refl

shift-truncated : Tr.T v ≡ + 0 ∷ + 1 ∷ + 2 ∷ []
shift-truncated = refl

nilpotent : Sh.iterate Tr.T 3 v ≡ + 0 ∷ + 0 ∷ + 0 ∷ []
nilpotent = refl

-- 5X² lies in the range of X²; low-range computes the preimage 5.
preimage : proj₁ (Tr.low-range 2 (+ 0 ∷ + 0 ∷ + 5 ∷ []) (refl , refl , tt)) ≡ + 5 ∷ + 0 ∷ + 0 ∷ []
preimage = refl

-- In ℤ as a bimodule over itself, with w = 2, a = 3, b = 5:
-- 3³·2 - 2·5³ = -196 = Σ_{j<3} 3ʲ (3·2 - 2·5) 5^(2-j).
module P = Polynomial.Perturbation (TensorUnit.bimodule {R = +-*-ring})

telescope : P.δ (+ 2) (+ 27) (+ 125) ≡ -[1+ 195 ]
telescope = refl

telescope-sum : P.δ (+ 2) (+ 27) (+ 125) ≡ _
telescope-sum = P.pow-defect (+ 2) (+ 3) (+ 5) 3

-- w = (1, -1): (1 + z)(1 - z) = 1 - z², which is 1 modulo z². Hence
-- (y - x)(y + x) = y² whenever x² = 0 and xy = yx.
module Ho = Polynomial.Homogeneous +-*-commutativeRing

w : ℕ → ℤ
w 0 = + 1
w _ = -[1+ 0 ]

roots : Ho.roots w 2 ≡ + 1 ∷ + 0 ∷ -[1+ 0 ] ∷ []
roots = refl

low : Tr.Low 1 (tail (Ho.roots w 2))
low = refl , tt

-- The flag product for these roots, applied to any x with x² = 0.
square : ∀ x y → x Tw.^ 2 ≡ + 0 → Ho.flag y x w 2 ≡ y Tw.^ 2
square x y nil = Ho.Truncate.homogenise x 2 nil y w 2 low
