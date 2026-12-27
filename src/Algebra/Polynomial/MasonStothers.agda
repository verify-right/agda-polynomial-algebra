{-# OPTIONS --safe --without-K #-}
-- abc for polynomials (the Mason–Stothers theorem).
--
-- Let F be a discrete field and a, b, c polynomials over F with a + b + c = 0, a and b coprime, and Wronskian
-- W = a b′ − a′ b ≠ 0. Then (`abc`)
--   max(deg a, deg b, deg c) + 1 + deg gcd(a, a′) + deg gcd(b, b′) + deg gcd(c, c′) ≤ deg a + deg b + deg c.
-- W ≠ 0 excludes the case where all three derivatives vanish; in characteristic 0 that is the case of constants.
--
-- Proof. A common divisor of x and x′ divides W for x = a, b and c, since the three pairs have the same Wronskian up to
-- sign. The divisors are pairwise coprime, so their product divides W, and deg W < deg x + deg y for any two x, y of
-- a, b, c. Hence deg z + 1 plus the degrees of the divisors is at most the sum for the third polynomial z. `bound` is
-- this statement for arbitrary common divisors u, v, w and a + b = c; `abc` is the case of the gcds.
--
-- The published theorem bounds the maximum by the degree of the radical, the product of the distinct irreducible
-- factors, minus 1. Here Σ (deg x − deg gcd(x, x′)) replaces the degree of the radical. x / gcd(x, x′) divides the
-- radical of x, so this form implies the published one, and it needs no factorization into irreducibles.
-- References: R. C. Mason, Diophantine Equations over Function Fields, LMS Lecture Note Series 96, Cambridge University
--   Press, 1984; N. Snyder, "An alternate proof of Mason's theorem", Elem. Math. 55 (2000), 93–94 (the proof by the
--   Wronskian).
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b) `Polynomial.abc`
--   (Mathlib/NumberTheory/FLT/MasonStothers.lean), stated with the radical.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.MasonStothers {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Polynomial.Base isField hiding (_+_)
open import Algebra.Polynomial.Congruence isField using (Coprime; coprime-sym)
open import Algebra.Polynomial.CoprimeDivisors isField using (coprime-divisors; coprime-sum; three-divide; ∣-resp; ∣-neg)
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
open import Algebra.Polynomial.Derivative isField using (_′; deriv-neg)
open import Algebra.Polynomial.Euclid isField _≟_ inverse using (GCD; gcd)
open import Algebra.Polynomial.Wronskian isField
import Algebra.Polynomial.Degree isField _≟_ as Deg
import Algebra.Polynomial.DegreeBound isField as Bound
open Bound.Decidable _≟_ using (degree-below; below-degree; degree-neg)
open Bound.Decidable.Field _≟_ inverse using (integral; degree-∣)
open Deg.Domain integral using (degree-*)
import Polynomial.IntegerSolver polyRing as P
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _<_; _⊔_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using ([])
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst; subst₂)

private
  -- The three bounds by two degrees give the bound for the maximum.
  maximum : ∀ x y z s → s < x + y → s < x + z → s < z + y → suc (x ⊔ y ⊔ z) + s ≤ x + y + z
  maximum x y z s xy xz zy with ℕP.⊔-sel (x ⊔ y) z | ℕP.⊔-sel x y
  ... | inj₂ e | _ rewrite e = subst₂ _≤_ (left z s) (rotate z x y) (ℕP.+-monoʳ-≤ z xy)
    where
    left : ∀ z s → z + suc s ≡ suc z + s
    left = solve-∀
    rotate : ∀ z x y → z + (x + y) ≡ x + y + z
    rotate = solve-∀
  ... | inj₁ e | inj₁ f rewrite e | f = subst₂ _≤_ (left x s) (rotate x y z) (ℕP.+-monoʳ-≤ x zy)
    where
    left : ∀ x s → x + suc s ≡ suc x + s
    left = solve-∀
    rotate : ∀ x y z → x + (z + y) ≡ x + y + z
    rotate = solve-∀
  ... | inj₁ e | inj₂ f rewrite e | f = subst₂ _≤_ (left y s) (rotate x y z) (ℕP.+-monoʳ-≤ y xz)
    where
    left : ∀ y s → y + suc s ≡ suc y + s
    left = solve-∀
    rotate : ∀ x y z → y + (x + z) ≡ x + y + z
    rotate = solve-∀

-- The bound for a + b = c and common divisors u of a, a′; v of b, b′; w of c, c′.
bound : ∀ {a b c u v w da db dc du dv dw} → a +ₚ b ≈ₚ c → Coprime a b → ¬ Zero (W a b) →
  Degree a da → Degree b db → Degree c dc → Degree u du → Degree v dv → Degree w dw →
  u ∣ a → u ∣ a ′ → v ∣ b → v ∣ b ′ → w ∣ c → w ∣ c ′ →
  suc (da ⊔ db ⊔ dc) + (du + dv + dw) ≤ da + db + dc
bound {a} {b} {c} {u} {v} {w} {da} {db} {dc} {du} {dv} {dw} sum ab nonzero A B C U V T ua ua′ vb vb′ wc wc′
  with view (W a b)
... | zero-poly z = ⊥-elim (nonzero z)
... | degree e E _ = maximum da db dc (du + dv + dw) (below E (W-below A< B<))
    (below (degree-cong (≈-sym (W-sumʳ {a} {b} {c} sum)) E) (W-below A< C<))
    (below (degree-cong (≈-sym (W-sumˡ {a} {b} {c} sum)) E) (W-below C< B<))
  where
  A< = degree-below A
  B< = degree-below B
  C< = degree-below C
  ac : Coprime a c
  ac = coprime-sum sum ab
  bc : Coprime b c
  bc = coprime-sum (≈-trans (+-comm b a) sum) (coprime-sym ab)
  product : (u *ₚ (v *ₚ w)) ∣ W a b
  product = three-divide (coprime-divisors ab ua vb) (coprime-divisors ac ua wc) (coprime-divisors bc vb wc)
    (W-divisorˡ b ua ua′) (W-divisorʳ a vb vb′) (∣-resp (W-sumʳ {a} {b} {c} sum) (W-divisorʳ a wc wc′))
  small : du + dv + dw ≤ e
  small = subst (_≤ e) (sym (ℕP.+-assoc du dv dw)) (degree-∣ (degree-* U (degree-* V T)) E product)
  below : ∀ {p n} → Degree p e → Bound.Below p n → du + dv + dw < n
  below D B = ℕP.≤-<-trans small (below-degree D B)

abc : ∀ {a b c da db dc ga gb gc} → a +ₚ b +ₚ c ≈ₚ [] → Coprime a b → ¬ Zero (W a b) →
  Degree a da → Degree b db → Degree c dc →
  Degree (GCD.g (gcd a (a ′))) ga → Degree (GCD.g (gcd b (b ′))) gb → Degree (GCD.g (gcd c (c ′))) gc →
  suc (da ⊔ db ⊔ dc) + (ga + gb + gc) ≤ da + db + dc
abc {a} {b} {c} sum ab nonzero A B C GA GB GC = bound sum′ ab nonzero A B (degree-neg C) GA GB GC
  (GCD.left ga) (GCD.right ga) (GCD.left gb) (GCD.right gb) (∣-neg (GCD.left gc))
  (∣-resp (≈-sym (deriv-neg c)) (∣-neg (GCD.right gc)))
  where
  ga = gcd a (a ′)
  gb = gcd b (b ′)
  gc = gcd c (c ′)
  sum′ : a +ₚ b ≈ₚ -ₚ c
  sum′ = ≈-trans (P.solve 3 (λ a b c → a P.:+ b P.:= (a P.:+ b P.:+ c) P.:+ P.:- c) ≈-refl a b c) (+-cong sum ≈-refl)
