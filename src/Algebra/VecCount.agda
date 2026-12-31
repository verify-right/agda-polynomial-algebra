{-# OPTIONS --safe --without-K #-}
-- Vectors over Fin q are counted by powers of q.
--
-- A vector v of length n with entries in Fin q is read as a base-q numeral:
-- `encode v : Fin (q ^ n)`. `decode` is the inverse. Both use the splitting
-- Fin (m * k) ≅ Fin m × Fin k of the standard library (`combine`, `remQuot`,
-- `Data.Fin.Properties.remQuot-combine` and `combine-remQuot`), so
--
--     #(Vec (Fin q) n) = q^n.
--
-- Used in `Algebra.Polynomial.MonicCount` to count monic polynomials of
-- degree n over a field with q elements.
-- Reference: Data.Fin.Properties.*↔× in the Agda standard library 2.4
--   (https://github.com/agda/agda-stdlib, file src/Data/Fin/Properties.agda),
--   which proves the same product decomposition as a bijection.
module Algebra.VecCount where

open import Data.Nat.Base using (ℕ; zero; suc; _^_)
open import Data.Fin.Base as F using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

-- Base-q numeral: the head is the most significant digit.
encode : ∀ {q n} → Vec (Fin q) n → Fin (q ^ n)
encode []       = F.zero
encode (x ∷ xs) = combine x (encode xs)

decode : ∀ q n → Fin (q ^ n) → Vec (Fin q) n
decode q zero i       = []
decode q (suc n) i    = proj₁ (remQuot {q} (q ^ n) i) ∷ decode q n (proj₂ (remQuot {q} (q ^ n) i))

------------------------------------------------------------------------
-- Computation rule for decode on a combined digit.

decode-combine : ∀ {q n} (x : Fin q) (y : Fin (q ^ n)) →
  decode q (suc n) (combine x y) ≡ x ∷ decode q n y
decode-combine x y = cong (λ p → proj₁ p ∷ decode _ _ (proj₂ p)) (remQuot-combine x y)

------------------------------------------------------------------------
-- Inverse laws.

decode-encode : ∀ {q n} (v : Vec (Fin q) n) → decode q n (encode v) ≡ v
decode-encode []       = refl
decode-encode (x ∷ xs) = trans (decode-combine x (encode xs)) (cong (x ∷_) (decode-encode xs))

encode-decode : ∀ {q} n (i : Fin (q ^ n)) → encode (decode q n i) ≡ i
encode-decode zero F.zero       = refl
encode-decode zero (F.suc ())
encode-decode {q} (suc n) i   = trans
  (cong (combine (proj₁ (remQuot {q} (q ^ n) i))) (encode-decode n (proj₂ (remQuot {q} (q ^ n) i))))
  (combine-remQuot {q} (q ^ n) i)

-- The bijection Vec (Fin q) n ≃ Fin (q ^ n), as a witness with both laws.
vec-count : ∀ q n → Σ (Vec (Fin q) n → Fin (q ^ n)) λ e →
  Σ (Fin (q ^ n) → Vec (Fin q) n) λ d → (∀ v → d (e v) ≡ v) × (∀ i → e (d i) ≡ i)
vec-count q n = encode , decode q n , decode-encode , encode-decode n
