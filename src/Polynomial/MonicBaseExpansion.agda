{-# OPTIONS --safe --cubical-compatible #-}
-- Base-G digit expansion for a monic G = X^p + g (g has p coefficients).
-- A polynomial with k·p coefficients is  r₀ + G·(r₁ + G·(r₂ + …)),  with digits r_u of p coefficients each.
-- `expand` is repeated monic short division (`Polynomial.MonicShortDivision`); `assemble` is Horner evaluation in G.
-- They are mutually inverse up to coefficientwise equality, so the digits are unique. In the mixed-radix basis of
-- the multiplicity-code note, G = Π_{a∈S}(X−a), p = |S|, and the digit r_u is the part of the polynomial on the
-- basis elements G^u·X^v, v < p.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MonicBaseExpansion {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
import Polynomial.Monic R as M
open M using (_≋_)
import Polynomial.MonicShortDivision R as D

module _ {p : ℕ} (g : Vec Carrier p) where

  -- Number of coefficients of a polynomial with k digits.
  size : ℕ → ℕ
  size zero    = 0
  size (suc k) = size k + p

  -- Digit lists compare coefficientwise.
  _≋ᵈ_ : ∀ {k} → Vec (Vec Carrier p) k → Vec (Vec Carrier p) k → Set _
  _≋ᵈ_ = Pointwise M._≋_

  -- Horner evaluation in G.
  assemble : ∀ {k} → Vec (Vec Carrier p) k → Vec Carrier (size k)
  assemble []       = []
  assemble (r ∷ rs) = M.compose g (assemble rs) r

  -- Repeated division by G.
  expand : ∀ k → Vec Carrier (size k) → Vec (Vec Carrier p) k
  expand zero    _ = []
  expand (suc k) w = D.remainder {n = size k} g w ∷ expand k (D.quotient {n = size k} g w)

  -- Division recovers the factors of q·G + r.
  divide-compose : ∀ {n} (q : Vec Carrier n) (r : Vec Carrier p) →
    D.quotient {n = n} g (M.compose g q r) M.≋ q × D.remainder {n = n} g (M.compose g q r) M.≋ r
  divide-compose {n} q r = M.unique g (D.quotient {n = n} g (M.compose g q r)) q (D.remainder {n = n} g (M.compose g q r)) r (D.reconstruct {n = _} g (M.compose g q r))

  divide-cong : ∀ {n} {w w′ : Vec Carrier (n + p)} → w ≋ w′ →
    D.quotient {n = n} g w ≋ D.quotient {n = n} g w′ × D.remainder {n = n} g w ≋ D.remainder {n = n} g w′
  divide-cong {n} {w} {w′} e = M.unique g _ _ _ _
    (M.≋-trans (D.reconstruct {n = n} g w) (M.≋-trans e (M.≋-sym (D.reconstruct {n = n} g w′))))

  expand-cong : ∀ k {w w′ : Vec Carrier (size k)} → w ≋ w′ → expand k w ≋ᵈ expand k w′
  expand-cong zero e = []
  expand-cong (suc k) e with divide-cong {n = size k} e
  ... | eq , er = er ∷ expand-cong k eq

  expand∘assemble : ∀ {k} (ds : Vec (Vec Carrier p) k) → expand k (assemble ds) ≋ᵈ ds
  expand∘assemble [] = []
  expand∘assemble (r ∷ rs) with divide-compose (assemble rs) r
  ... | eq , er = er ∷ PW.trans M.≋-trans (expand-cong _ eq) (expand∘assemble rs)

  assemble∘expand : ∀ k (w : Vec Carrier (size k)) → assemble (expand k w) M.≋ w
  assemble∘expand zero [] = []
  assemble∘expand (suc k) w = M.≋-trans (M.compose-cong g (assemble∘expand k _) M.≋-refl) (D.reconstruct {n = size k} g w)
