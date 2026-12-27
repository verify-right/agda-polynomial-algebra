{-# OPTIONS --safe --without-K #-}
-- Pullback squares of finite sets, given by their elements:
--     P --q--> Y
--   p |        | g
--     X --f--> Z
module Algebra.FibreFold.Pullback where

open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym)

record Pullback {n m k l} (p : Fin l → Fin n) (q : Fin l → Fin m)
                (f : Fin n → Fin k) (g : Fin m → Fin k) : Set where
  field
    commutes : ∀ t → f (p t) ≡ g (q t)
    lift     : ∀ x y → f x ≡ g y → Σ (Fin l) λ t → p t ≡ x × q t ≡ y
    unique   : ∀ {s t} → p s ≡ p t → q s ≡ q t → s ≡ t

transpose : ∀ {n m k l} {p : Fin l → Fin n} {q : Fin l → Fin m} {f : Fin n → Fin k} {g : Fin m → Fin k} →
  Pullback p q f g → Pullback q p g f
transpose P = record
  { commutes = λ t → sym (commutes t)
  ; lift = λ y x e → let t , px , qy = lift x y (sym e) in t , qy , px
  ; unique = λ q≡ p≡ → unique p≡ q≡ }
  where open Pullback P
