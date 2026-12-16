{-# OPTIONS --safe --without-K #-}
-- Multilinear polynomials inside `Polynomial.Multivariate`.
-- A coefficient table c : {0,1}^n → R (`Polynomial.MultilinearTransform`) is the polynomial
--     toPoly c = Σ_S c_S Π_{i∈S} x_i   ∈ R[x₀..x_{n−1}]      (every individual degree ≤ 1),
-- built by  toPoly c = toPoly(c|x₀=0) + x₀·toPoly(c|x₀=1),  i.e. the list  [toPoly (lo c), toPoly (hi c)]  in x₀.
--   * `eval-toPoly`    : evaluation of toPoly c at any point is `monoEval c`; with `mle-zeta`, the multilinear extension
--                        of the evaluation table `zeta c` is the same function;
--   * `fromPoly∘toPoly`: reading the coefficients of x₀⁰ and x₀¹ recursively recovers the table.
-- The Boolean-cube evaluation table of toPoly c is therefore `zeta c`, and `mobius` recovers the coefficients from it
-- (`Polynomial.MultilinearTransform.mobius∘zeta`).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MultilinearPoly {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using () renaming (zero to fz; suc to fs)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
import Algebra.Morphism.Construct.Identity as Id
open import Polynomial.Multilinear R using (Table)
open import Polynomial.MultilinearTransform R using (lo; hi; monoEval; _≐_)
open import Polynomial.Multivariate R using (Multi; Poly; module Eval)
import Polynomial.ListRing
import Data.List.Base as L
private module R = CommutativeRing R

module Ev = Eval R (λ x → x) (Id.isRingHomomorphism R.rawRing R.refl)

toPoly : ∀ {n} → Table n → Poly n
toPoly {zero} c = c []
toPoly {suc n} c = toPoly (lo c) L.∷ toPoly (hi c) L.∷ L.[]

eval-toPoly : ∀ {n} (c : Table n) (rs : Vec R.Carrier n) → Ev.ev n (toPoly c) (lookup rs) R.≈ monoEval c rs
eval-toPoly {zero} c [] = R.refl
eval-toPoly {suc n} c (r ∷ rs) = R.+-cong (eval-toPoly (lo c) rs) (R.*-cong R.refl (R.trans (R.+-cong (eval-toPoly (hi c) rs) (R.trans (R.*-cong R.refl R.refl) (R.zeroʳ r))) (R.+-identityʳ _)))

-- Recover the coefficient table.
fromPoly : ∀ {n} → Poly n → Table n
fromPoly {zero} p [] = p
fromPoly {suc n} p (false ∷ s) = fromPoly (Polynomial.ListRing.coeff (Multi n) p 0) s
fromPoly {suc n} p (true ∷ s) = fromPoly (Polynomial.ListRing.coeff (Multi n) p 1) s

fromPoly∘toPoly : ∀ {n} (c : Table n) → fromPoly (toPoly c) ≐ c
fromPoly∘toPoly {zero} c [] = R.refl
fromPoly∘toPoly {suc n} c (false ∷ s) = fromPoly∘toPoly (lo c) s
fromPoly∘toPoly {suc n} c (true ∷ s) = fromPoly∘toPoly (hi c) s

-- The multilinear extension of the cube evaluations `zeta c` is evaluation of toPoly c.
open import Polynomial.Multilinear R using (mle)
open import Polynomial.MultilinearTransform R using (zeta; mle-zeta)
mle-zeta-eval : ∀ {n} (c : Table n) (rs : Vec R.Carrier n) → mle (zeta c) rs R.≈ Ev.ev n (toPoly c) (lookup rs)
mle-zeta-eval c rs = R.trans (mle-zeta c rs) (R.sym (eval-toPoly c rs))
