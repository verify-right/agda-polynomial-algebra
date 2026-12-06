{-# OPTIONS --safe --cubical-compatible #-}
-- Split coefficients into residue classes of their exponents.
-- See Haböck, "A summary on the FRI low degree test",
-- https://eprint.iacr.org/2022/1216, §3.1.
module Polynomial.ResidueSplit where

open import Level using (Level)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; combine; quotient; remainder)
import Data.Fin.Properties as F
open import Data.Vec.Base using (Vec; lookup; tabulate)
import Data.Vec.Properties as V
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

-- Input index i*a+j belongs to residue j, at index i of that part.
split : ∀ {ℓ} {A : Set ℓ} {a k} → Vec A (k * a) → Vec (Vec A k) a
split {a = a} {k} xs = tabulate (λ j → tabulate (λ i → lookup xs (combine i j)))

merge : ∀ {ℓ} {A : Set ℓ} {a k} → Vec (Vec A k) a → Vec A (k * a)
merge {a = a} {k} parts = tabulate (λ z → lookup (lookup parts (remainder {m = k} a z)) (quotient {m = k} a z))

merge-split : ∀ {ℓ} {A : Set ℓ} {a k} (xs : Vec A (k * a)) → merge {a = a} {k = k} (split {a = a} {k = k} xs) ≡ xs
merge-split {a = a} {k} xs = trans (V.tabulate-cong point) (V.tabulate∘lookup xs)
  where
  point : ∀ (z : Fin (k * a)) → lookup (lookup (split {a = a} {k = k} xs) (remainder {m = k} a z)) (quotient {m = k} a z) ≡ lookup xs z
  point z = trans (cong (λ v → lookup v (quotient {m = k} a z)) (V.lookup∘tabulate _ (remainder {m = k} a z)))
    (trans (V.lookup∘tabulate _ (quotient {m = k} a z)) (cong (lookup xs) (F.combine-remQuot {n = k} a z)))

split-merge : ∀ {ℓ} {A : Set ℓ} {a k} (parts : Vec (Vec A k) a) → split {a = a} {k = k} (merge {a = a} {k = k} parts) ≡ parts
split-merge {a = a} {k} parts = trans (V.tabulate-cong outer) (V.tabulate∘lookup parts)
  where
  outer : ∀ (j : Fin a) → tabulate (λ i → lookup (merge parts) (combine i j)) ≡ lookup parts j
  outer j = trans (V.tabulate-cong (inner j)) (V.tabulate∘lookup (lookup parts j))
    where
    inner : ∀ (j : Fin a) (i : Fin k) → lookup (merge {a = a} {k = k} parts) (combine i j) ≡ lookup (lookup parts j) i
    inner j i = trans (V.lookup∘tabulate _ (combine i j))
      (cong (λ pair → lookup (lookup parts (proj₂ pair)) (proj₁ pair)) (F.remQuot-combine {n = k} {k = a} i j))

-- Group residue classes back into consecutive exponent blocks.
rows : ∀ {ℓ} {A : Set ℓ} {a k} → Vec (Vec A k) a → Vec (Vec A a) k
rows {a = a} {k} parts = tabulate (λ i → tabulate (λ j → lookup (lookup parts j) i))

concat-rows : ∀ {ℓ} {A : Set ℓ} {a k} (parts : Vec (Vec A k) a) →
  Data.Vec.Base.concat (rows {a = a} {k = k} parts) ≡ merge {a = a} {k = k} parts
concat-rows {a = a} {k} parts = trans (sym (V.tabulate∘lookup _))
  (trans (V.tabulate-cong point) (V.tabulate∘lookup _))
  where
  import Data.Vec.Base
  rs = rows {a = a} {k = k} parts
  point : ∀ (z : Fin (k * a)) → lookup (Data.Vec.Base.concat rs) z ≡ lookup (merge {a = a} {k = k} parts) z
  point z = trans (cong (lookup (Data.Vec.Base.concat rs)) (sym (F.combine-remQuot {n = k} a z)))
    (trans (V.lookup-concat rs (quotient {m = k} a z) (remainder {m = k} a z))
      (trans (cong (λ v → lookup v (remainder {m = k} a z)) (V.lookup∘tabulate _ (quotient {m = k} a z)))
        (trans (V.lookup∘tabulate _ (remainder {m = k} a z)) (sym (V.lookup∘tabulate _ z)))))
