{-# OPTIONS --safe --cubical-compatible #-}
-- Division by a monic polynomial over an arbitrary commutative ring.
--
-- Polynomials are coefficient vectors, lowest degree first. A monic f of
-- degree p is given by its lower coefficients g : Vec Carrier p, so
-- f = g₀ + g₁X + … + g_{p−1}X^{p−1} + X^p. No inverses are needed: the
-- leading coefficient of f is 1.
--
--   * `compose g q r` is the coefficient vector of q·f + r (length n + p).
--   * `divide g w` returns (q, r) with r of length p (`reconstruct`):
--       q·f + r = w, as coefficient vectors padded with p zeros.
--   * `unique`: q·f + r = q′·f + r′ with r, r′ of length p forces q = q′ and
--     r = r′. With `reconstruct` this is existence and uniqueness of
--     quotient and remainder, and it gives cancellation of f
--     (`cancel`: q·f = q′·f ⇒ q = q′).
-- Generalizes the division over GF(2⁸) in agda-hqc `HQC.PolynomialDivision`
-- (same algorithm, any commutative ring, setoid equality).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Monic {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; replicate; head; tail; init; last; zipWith; _∷ʳ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Vector semiring using (eval; eval-cong)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)

-- Coefficientwise equality.
infix 4 _≋_
_≋_ : ∀ {n} → Vec Carrier n → Vec Carrier n → Set _
_≋_ = Pointwise _≈_

≋-refl : ∀ {n} {u : Vec Carrier n} → u ≋ u
≋-refl = PW.refl refl

≋-sym : ∀ {n} {u v : Vec Carrier n} → u ≋ v → v ≋ u
≋-sym = PW.sym sym

≋-trans : ∀ {n} {u v w : Vec Carrier n} → u ≋ v → v ≋ w → u ≋ w
≋-trans = PW.trans trans

zeros : ∀ p → Vec Carrier p
zeros p = replicate p 0#

------------------------------------------------------------------------
-- One division step.

-- (r + h·g) followed by h: the coefficients of h·X^p·… restored.
restore : ∀ {p} → Vec Carrier p → Carrier → Vec Carrier p → Vec Carrier (suc p)
restore [] h [] = h ∷ []
restore (g ∷ gs) h (r ∷ rs) = (r + h * g) ∷ restore gs h rs

-- Cancel the top coefficient: xs − last(xs)·f, without its (zero) top.
cancelTop : ∀ {p} → Carrier → Vec Carrier p → Vec Carrier (suc p) → Vec Carrier p
cancelTop h [] (x ∷ []) = []
cancelTop h (g ∷ gs) (x ∷ xs) = (x - h * g) ∷ cancelTop h gs xs

top : ∀ {p} → Vec Carrier (suc p) → Carrier
top (x ∷ []) = x
top (x ∷ y ∷ xs) = top (y ∷ xs)

step : ∀ {p} → Vec Carrier p → Vec Carrier (suc p) → Vec Carrier p
step g xs = cancelTop (top xs) g xs

private
  undo : ∀ x y → (x - y) + y ≈ x
  undo x y = trans (+-assoc x (- y) y) (trans (+-cong refl (-‿inverseˡ y)) (+-identityʳ x))

  cancel-add : ∀ {r r′} h → r + h ≈ r′ + h → r ≈ r′
  cancel-add {r} {r′} h eq = trans (sym (undo′ r h)) (trans (+-cong eq refl) (undo′ r′ h))
    where
    undo′ : ∀ x y → (x + y) - y ≈ x
    undo′ x y = trans (+-assoc x y (- y)) (trans (+-cong refl (-‿inverseʳ y)) (+-identityʳ x))

-- restore undoes step.
undo-step : ∀ {p} (g : Vec Carrier p) (xs : Vec Carrier (suc p)) → restore g (top xs) (step g xs) ≋ xs
undo-step [] (x ∷ []) = refl ∷ []
undo-step (g ∷ gs) (x ∷ y ∷ xs) = undo x (top (y ∷ xs) * g) ∷ undo-step gs (y ∷ xs)

top-restore : ∀ {p} (g : Vec Carrier p) h r → top (restore g h r) ≡ h
top-restore [] h [] = Eq.refl
top-restore (g ∷ []) h (r ∷ []) = Eq.refl
top-restore (g ∷ g′ ∷ gs) h (r ∷ r′ ∷ rs) = top-restore (g′ ∷ gs) h (r′ ∷ rs)

restore-cong : ∀ {p} (g : Vec Carrier p) {h h′ r r′} → h ≈ h′ → r ≋ r′ → restore g h r ≋ restore g h′ r′
restore-cong [] eh [] = eh ∷ []
restore-cong (g ∷ gs) eh (er ∷ ers) = +-cong er (*-cong eh refl) ∷ restore-cong gs eh ers

top-cong : ∀ {p} {u v : Vec Carrier (suc p)} → u ≋ v → top u ≈ top v
top-cong (e ∷ []) = e
top-cong (_ ∷ e ∷ es) = top-cong (e ∷ es)

headᵖ : ∀ {p} {u v : Vec Carrier (suc p)} → u ≋ v → head u ≈ head v
headᵖ (e ∷ _) = e

tailᵖ : ∀ {p} {u v : Vec Carrier (suc p)} → u ≋ v → tail u ≋ tail v
tailᵖ (_ ∷ es) = es

cons-ht : ∀ {p} (u : Vec Carrier (suc p)) → (head u ∷ tail u) ≋ u
cons-ht (x ∷ xs) = ≋-refl

-- Equal restorations have equal tops and equal remainders.
restore-injective : ∀ {p} (g : Vec Carrier p) {h h′ r r′} → restore g h r ≋ restore g h′ r′ → h ≈ h′ × r ≋ r′
restore-injective [] {r = []} {[]} (e ∷ []) = e , []
restore-injective (g ∷ gs) {h} {h′} {r ∷ rs} {r′ ∷ rs′} (e ∷ es) =
  let eh , ers = restore-injective gs es
  in eh , cancel-add (h * g) (trans e (+-cong refl (*-cong (sym eh) refl))) ∷ ers

------------------------------------------------------------------------
-- Quotient and remainder.

-- q·f + r.
compose : ∀ {p n} → Vec Carrier p → Vec Carrier n → Vec Carrier p → Vec Carrier (n ℕ.+ p)
compose g [] r = r
compose g (h ∷ q) r = head (restore g h r) ∷ compose g q (tail (restore g h r))

divide : ∀ {p n} → Vec Carrier p → Vec Carrier n → Vec Carrier n × Vec Carrier p
divide {p} g [] = [] , zeros p
divide g (a ∷ as) =
  let q , r = divide g as
  in top (a ∷ r) ∷ q , step g (a ∷ r)

quotient : ∀ {p n} → Vec Carrier p → Vec Carrier n → Vec Carrier n
quotient g w = proj₁ (divide g w)

remainder : ∀ {p n} → Vec Carrier p → Vec Carrier n → Vec Carrier p
remainder g w = proj₂ (divide g w)

compose-cong : ∀ {p n} (g : Vec Carrier p) {q q′ : Vec Carrier n} {r r′} → q ≋ q′ → r ≋ r′ → compose g q r ≋ compose g q′ r′
compose-cong g [] er = er
compose-cong g (eh ∷ eq) er = headᵖ (restore-cong g eh er) ∷ compose-cong g eq (tailᵖ (restore-cong g eh er))

-- q·f + r = w (padded with p zeros).
reconstruct : ∀ {p n} (g : Vec Carrier p) (w : Vec Carrier n) →
  compose g (quotient g w) (remainder g w) ≋ w ++ zeros p
reconstruct g [] = ≋-refl
reconstruct g (a ∷ as) = headᵖ e ∷ ≋-trans (compose-cong g ≋-refl (tailᵖ e)) (reconstruct g as)
  where e = undo-step g (a ∷ remainder g as)

-- Quotient and remainder are unique.
unique : ∀ {p n} (g : Vec Carrier p) (q q′ : Vec Carrier n) (r r′ : Vec Carrier p) →
  compose g q r ≋ compose g q′ r′ → q ≋ q′ × r ≋ r′
unique g [] [] r r′ e = [] , e
unique g (h ∷ q) (h′ ∷ q′) r r′ (e ∷ es) =
  let eq , exs = unique g q q′ (tail (restore g h r)) (tail (restore g h′ r′)) es
      eh , er = restore-injective g (≋-trans (≋-sym (cons-ht (restore g h r))) (≋-trans (e ∷ exs) (cons-ht (restore g h′ r′))))
  in (eh ∷ eq) , er

-- Cancellation of a monic polynomial: q·f = q′·f ⇒ q = q′.
cancel : ∀ {p n} (g : Vec Carrier p) (q q′ : Vec Carrier n) → compose g q (zeros p) ≋ compose g q′ (zeros p) → q ≋ q′
cancel {p} g q q′ e = proj₁ (unique g q q′ (zeros p) (zeros p) e)

-- The remainder depends only on w up to ≋.
remainder-cong : ∀ {p n} (g : Vec Carrier p) {w w′ : Vec Carrier n} → w ≋ w′ → remainder g w ≋ remainder g w′
remainder-cong g {w} {w′} e = proj₂ (unique g _ _ _ _
  (≋-trans (reconstruct g w) (≋-trans (PW.++⁺ e ≋-refl) (≋-sym (reconstruct g w′)))))

