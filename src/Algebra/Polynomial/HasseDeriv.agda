{-# OPTIONS --safe --without-K #-}
-- Hasse derivatives of polynomials, as polynomials, over any commutative ring.
--
-- H_k g is the coefficient of T^k in g(X + T), an element of A[X][T]:
--   jet g = (g viewed in A[X][T])(X + T),     hasse k g = coeff (jet g) k.
-- No division occurs, so the definition works in every characteristic.
-- Because g ↦ g(X + T) is a ring homomorphism A[X] → A[X][T]
-- (`Polynomial.ListTaylor.compose-*` over the ring A[X]), the Leibniz rule is
-- the formula for the coefficients of a product:
--   H_k (g h) = Σ_{i ≤ k} H_i g · H_{k-i} h                       (`leibniz`).
-- Linearity: `hasse-+`, `hasse-·`. Further laws: H_0 g = g (`hasse-zero`); deg H_k g ≤ deg g
-- (`hasse-below`, with `Below` from `Algebra.Polynomial.DegreeBound`), and the
-- recursion  H_{k+1}(c + X·q) = X·H_{k+1} q + H_k q  (`hasse-suc-cons`).
-- Evaluating the coefficients at a point a gives the jets of
-- `Polynomial.ListTaylor.taylor`.
-- Reference: H. Hasse, "Theorie der höheren Differentiale in einem
-- algebraischen Funktionenkörper mit vollkommenem Konstantenkörper bei
-- beliebiger Charakteristik", J. reine angew. Math. 175 (1936);
-- Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
-- `Polynomial.hasseDeriv`, `Polynomial.hasseDeriv_mul`
-- (Mathlib/Algebra/Polynomial/HasseDeriv.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.HasseDeriv {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.DegreeBound isRing using (Below; below; vanish; below-cong; below-mono; below-+)
import Polynomial.ListRing as LR
import Polynomial.ListTaylor as LT
import Polynomial.CauchyProduct as CP
import Polynomial.BoundedSum as BS
import Polynomial.Map as Map
open import Polynomial.Multivariate Ring using (const-hom)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; z≤n; s≤s)
open import Data.List.Base using ([]; _∷_)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

private
  module L = LR Ring
  module Q = LR polyRing
  module QT = LT polyRing
  module M = Map Ring polyRing const (const-hom Ring)

-- The ring A[X] embedded in A[X][T] coefficientwise, and g(X + T).
embed : Poly → Q.Poly
embed = M.mapP

jet : Poly → Q.Poly
jet g = QT.taylor X (embed g)

hasse : ℕ → Poly → Poly
hasse k g = Q.coeff (jet g) k

------------------------------------------------------------------------
-- Ring laws of the jet.

jet-cong : ∀ {g h} → g ≈ₚ h → jet g Q.≈ₚ jet h
jet-cong e = QT.compose-cong (QT.plus X) (M.map-cong e)

hasse-cong : ∀ k {g h} → g ≈ₚ h → hasse k g ≈ₚ hasse k h
hasse-cong k e = Q.at (jet-cong e) k

jet-* : ∀ g h → jet (g *ₚ h) Q.≈ₚ jet g Q.*ₚ jet h
jet-* g h = Q.≈-trans (QT.compose-cong (QT.plus X) (M.map-* g h)) (QT.compose-* (embed g) (embed h) (QT.plus X))

-- The Leibniz rule.
leibniz : ∀ k g h → hasse k (g *ₚ h) ≈ₚ BS.sumN polyRing (suc k) (λ i → hasse i g *ₚ hasse (k ∸ i) h)
leibniz k g h = ≈-trans (Q.at (jet-* g h) k) (CP.coeff-* polyRing (jet g) (jet h) k)

------------------------------------------------------------------------
-- H_k is A-linear.

jet-+ : ∀ g h → jet (g +ₚ h) Q.≈ₚ jet g Q.+ₚ jet h
jet-+ g h = Q.≈-trans (QT.compose-cong (QT.plus X) (M.map-+ g h)) (QT.compose-+ (embed g) (embed h) (QT.plus X))

hasse-+ : ∀ k g h → hasse k (g +ₚ h) ≈ₚ hasse k g +ₚ hasse k h
hasse-+ k g h = ≈-trans (Q.at (jet-+ g h) k) (Q.coeff-+ (jet g) (jet h) k)

jet-· : ∀ a g → jet (a · g) Q.≈ₚ const a Q.· jet g
jet-· a g = Q.≈-trans (QT.compose-cong (QT.plus X) (M.map-· a g)) (QT.compose-· (const a) (embed g) (QT.plus X))

-- H_k (a·g) = a·H_k g for a scalar a ∈ A.
hasse-· : ∀ a k g → hasse k (a · g) ≈ₚ a · hasse k g
hasse-· a k g = ≈-trans (Q.at (jet-· a g) k)
  (≈-trans (Q.coeff-· (const a) (jet g) k) (≈-trans (*-comm (const a) (hasse k g)) (*-const (hasse k g) a)))

------------------------------------------------------------------------
-- Recursion on the coefficients of g.

hasse-[] : ∀ k → hasse k [] ≈ₚ []
hasse-[] k = ≈-refl

private
  -- Coefficients of (X ∷ 1 ∷ []) · s in A[X][T].
  plusX-0 : ∀ s → Q.coeff (QT.plus X Q.*ₚ s) 0 ≈ₚ X *ₚ Q.coeff s 0
  plusX-0 s = ≈-trans (Q.coeff-*-cons X (const 1# ∷ []) s 0) (+-identityʳₚ (X *ₚ Q.coeff s 0))
  
  plusX-suc : ∀ s k → Q.coeff (QT.plus X Q.*ₚ s) (suc k) ≈ₚ X *ₚ Q.coeff s (suc k) +ₚ Q.coeff s k
  plusX-suc s k = ≈-trans (Q.coeff-*-cons X (const 1# ∷ []) s (suc k))
    (+-cong ≈-refl (≈-trans (Q.coeff-*-cons (const 1#) [] s k) (≈-trans (+-cong (*-identityˡ (Q.coeff s k)) (nil k)) (+-identityʳₚ _))))
    where
    nil : ∀ k → Q.coeff ([] ∷ [] Q.*ₚ s) k ≈ₚ []
    nil zero = ≈-refl
    nil (suc k) = ≈-refl

hasse-zero-cons : ∀ c q → hasse 0 (c ∷ q) ≈ₚ const c +ₚ X *ₚ hasse 0 q
hasse-zero-cons c q = ≈-trans (Q.coeff-+ (Q.const (const c)) (QT.plus X Q.*ₚ jet q) 0)
  (+-cong ≈-refl (plusX-0 (jet q)))

hasse-suc-cons : ∀ k c q → hasse (suc k) (c ∷ q) ≈ₚ X *ₚ hasse (suc k) q +ₚ hasse k q
hasse-suc-cons k c q = ≈-trans (Q.coeff-+ (Q.const (const c)) (QT.plus X Q.*ₚ jet q) (suc k))
  (≈-trans (+-cong (≈-refl {[]}) (plusX-suc (jet q) k)) ≈-refl)

-- H_0 g = g.
hasse-zero : ∀ g → hasse 0 g ≈ₚ g
hasse-zero [] = ≈-refl
hasse-zero (c ∷ q) = ≈-trans (hasse-zero-cons c q)
  (≈-trans (+-cong {const c} {const c} ≈-refl (L.*-congʳ X (hasse-zero q))) (≈-sym (L.cons-decompose c q)))

------------------------------------------------------------------------
-- Differentiation does not raise the degree bound.

private
  below-shift : ∀ {p m} → Below p m → Below (0# ∷ p) (suc m)
  below-shift B = below λ { (suc i) (s≤s le) → vanish B i le }

  below-shift-zero : ∀ {p} → Below p 0 → Below (0# ∷ p) 0
  below-shift-zero B = below λ { zero _ → refl ; (suc i) _ → vanish B i z≤n }

  suc-cons : ∀ k c q → hasse (suc k) (c ∷ q) ≈ₚ (0# ∷ hasse (suc k) q) +ₚ hasse k q
  suc-cons k c q = ≈-trans (hasse-suc-cons k c q) (+-cong (L.X-shift (hasse (suc k) q)) ≈-refl)

  below-tail : ∀ {c q m} → Below (c ∷ q) (suc m) → Below q m
  below-tail B = below λ i le → vanish B (suc i) (s≤s le)

  below-tail-zero : ∀ {c q} → Below (c ∷ q) 0 → Below q 0
  below-tail-zero B = below λ i le → vanish B (suc i) z≤n

hasse-below : ∀ {g m} k → Below g m → Below (hasse k g) m
hasse-below {[]} k B = below λ i _ → refl
hasse-below {c ∷ q} {m} zero B = below-cong (≈-sym (hasse-zero (c ∷ q))) B
hasse-below {c ∷ q} {zero} (suc k) B = below-cong (≈-sym (suc-cons k c q))
  (below-+ (below-shift-zero (hasse-below (suc k) (below-tail-zero B))) (hasse-below k (below-tail-zero B)))
hasse-below {c ∷ q} {suc m} (suc k) B = below-cong (≈-sym (suc-cons k c q))
  (below-+ (below-shift (hasse-below (suc k) (below-tail B))) (below-mono (ℕP.n≤1+n m) (hasse-below k (below-tail B))))
