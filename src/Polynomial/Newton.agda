{-# OPTIONS --safe --cubical-compatible #-}
-- Newton interpolation by divided differences over a commutative ring.
-- Only the differences of the given nodes need inverses, and those
-- inverses are supplied as data.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Newton {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base using (suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tail)
open import Data.Fin.Base as F using (Fin)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Data.Product.Base using (_×_; Σ; _,_; proj₁; proj₂)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
import Algebra.Properties.Monoid *-monoid as Multiplicative
open import Polynomial.Division R public

-- For each node, an inverse of its difference to every later node.
Units : ∀ {n} → Vec Carrier n → Set (c ⊔ ℓ)
Units [] = ⊤
Units (r ∷ rs) = ((i : Fin _) → Σ Carrier (λ u → (lookup rs i - r) * u ≈ 1#)) × Units rs

private
  cancel : ∀ a b → (a + b) - b ≈ a
  cancel a b = trans (+-assoc a b (- b))
    (trans (+-cong refl (-‿inverseʳ b)) (+-identityʳ a))

  restore : ∀ a b → a + (b - a) ≈ b
  restore a b = trans (Add.x∙yz≈y∙xz a b (- a))
    (trans (+-cong refl (-‿inverseʳ a)) (+-identityʳ b))

  cancel-left : ∀ a b → (a - b) + b ≈ a
  cancel-left a b = trans (+-assoc a (- b) b)
    (trans (+-cong refl (-‿inverseˡ b)) (+-identityʳ a))

  constant : ∀ a x → a + x * 0# ≈ a
  constant a x = trans (+-cong refl (zeroʳ x)) (+-identityʳ a)

  unit-action : ∀ d u t → d * u ≈ 1# → d * (u * t) ≈ t
  unit-action d u t h = Multiplicative.cancelˡ h t

-- Coefficients of y + (X - r) q, with no degree cast or trimming.
join : ∀ {n} → Carrier → Carrier → Vec Carrier n → Vec Carrier (suc n)
join r y [] = y ∷ []
join r y (c ∷ cs) = (y - r * c) ∷ join r c cs

private
  at-centre : ∀ {n} r y (q : Vec Carrier n) → eval (join r y q) r ≈ y
  at-centre r y [] = constant y r
  at-centre r y (c ∷ cs) = trans (+-cong refl (*-cong refl (at-centre r c cs)))
    (cancel-left y (r * c))

  slopes-join : ∀ {n} r y (q : Vec Carrier n) → slopes (tail (join r y q)) r ≈ᵖ q
  slopes-join r y [] ()
  slopes-join r y (c ∷ []) F.zero = at-centre r c []
  slopes-join r y (c ∷ d ∷ ds) F.zero = at-centre r c (d ∷ ds)
  slopes-join r y (c ∷ d ∷ ds) (F.suc i) = slopes-join r c (d ∷ ds) i

  assemble : ∀ {n} r (p : Vec Carrier (suc n)) y (q : Vec Carrier n) →
    y ≈ eval p r → q ≈ᵖ slopes (tail p) r → join r y q ≈ᵖ p
  assemble r (a ∷ []) y [] h e F.zero = trans h (constant a r)
  assemble r (a ∷ b ∷ bs) y (c ∷ cs) h e F.zero =
    trans (+-cong h (-‿cong (*-cong refl (e F.zero)))) (cancel a (r * eval (b ∷ bs) r))
  assemble r (a ∷ b ∷ bs) y (c ∷ cs) h e (F.suc i) =
    assemble r (b ∷ bs) c cs (e F.zero) (λ j → e (F.suc j)) i

eval-join : ∀ {n} r y (q : Vec Carrier n) x → eval (join r y q) x ≈ y + (x - r) * eval q x
eval-join r y q x = trans (division (join r y q) r x)
  (+-cong (at-centre r y q) (*-cong refl
    (eval-cong (slopes (tail (join r y q)) r) q (slopes-join r y q) x)))

interpolate : ∀ {n} (rs : Vec Carrier n) → Units rs → (Fin n → Carrier) → Vec Carrier n
interpolate [] units y = []
interpolate (r ∷ rs) (gaps , units) y = join r (y F.zero)
  (interpolate rs units (λ i → proj₁ (gaps i) * (y (F.suc i) - y F.zero)))

-- The interpolant takes the prescribed value at every node.
at-nodes : ∀ {n} (rs : Vec Carrier n) (units : Units rs) y (i : Fin n) →
  eval (interpolate rs units y) (lookup rs i) ≈ y i
at-nodes (r ∷ rs) (gaps , units) y F.zero = at-centre r (y F.zero)
  (interpolate rs units (λ j → proj₁ (gaps j) * (y (F.suc j) - y F.zero)))
at-nodes (r ∷ rs) (gaps , units) y (F.suc i) =
  trans (eval-join r (y F.zero) (interpolate rs units reduced) x)
  (trans (+-cong refl (*-cong refl (at-nodes rs units reduced i)))
  (trans (+-cong refl (unit-action (x - r) (proj₁ (gaps i)) (y (F.suc i) - y F.zero)
                                    (proj₂ (gaps i))))
    (restore (y F.zero) (y (F.suc i)))))
  where
  x = lookup rs i
  reduced = λ j → proj₁ (gaps j) * (y (F.suc j) - y F.zero)

-- Interpolating any table of values of p recovers every coefficient of p.
recover : ∀ {n} (rs : Vec Carrier n) (units : Units rs) y (p : Vec Carrier n) →
  (∀ i → y i ≈ eval p (lookup rs i)) → interpolate rs units y ≈ᵖ p
recover [] units y [] h ()
recover (r ∷ rs) (gaps , units) y (a ∷ as) h =
  assemble r (a ∷ as) (y F.zero) (interpolate rs units reduced)
    (h F.zero) (recover rs units reduced (slopes as r) step)
  where
  p = a ∷ as
  reduced = λ j → proj₁ (gaps j) * (y (F.suc j) - y F.zero)
  step : ∀ i → reduced i ≈ eval (slopes as r) (lookup rs i)
  step i = trans (*-cong refl (+-cong (trans (h (F.suc i)) (division p r x)) (-‿cong (h F.zero))))
    (trans (*-cong refl (trans (+-cong (+-comm (eval p r) (d * t)) refl)
      (cancel (d * t) (eval p r))))
      (unit-action (proj₁ (gaps i)) d t (trans (*-comm (proj₁ (gaps i)) d) (proj₂ (gaps i)))))
    where
    x = lookup rs i
    d = x - r
    t = eval (slopes as r) x
