{-# OPTIONS --safe --cubical-compatible #-}
-- The algebraic core of batch polynomial evaluation (Arnon, Chiesa,
-- Fenzi, Yogev, "Interactive Proofs for Batch Polynomial Evaluation",
-- ePrint 2026/448, https://eprint.iacr.org/2026/448, Lemma 3.1 with
-- wᵢ = X − aᵢ and uᵢ = p − bᵢ; a specialization).
--
-- For claims (a₁, b₁), …, (a_m, b_m) about a function p, let
--   A(x) = Πⱼ (x − aⱼ)                              (`vanishing`),
--   N(x) = Σᵢ (p(x) − bᵢ)·Πⱼ≠ᵢ (x − aⱼ)              (`numerator`),
-- so N/A = Σᵢ (p − bᵢ)/(X − aᵢ) away from the aᵢ. The lemma's proof shows
-- that a low-degree v close to N/A gives the polynomial identity
-- N = v·A; this module proves the step after that:
--   * `numerator-at`: N(aℓ) = (p(aℓ) − bℓ)·Πⱼ≠ℓ (aℓ − aⱼ);
--   * `sound`: if N(x) = v(x)·A(x) for all x, the aᵢ are pairwise distinct
--     and R is nontrivial with no zero divisors, every claim holds:
--     p(aᵢ) = bᵢ.
--   * `Agreement.agreement-sound`: if a polynomial g of degree ≤ D equals
--     N − v·A and vanishes at more than D distinct points, every claim
--     holds (root bound `Polynomial.Roots.roots-bound`; needs a ≈ 0
--     decidable). In 2026/448, D = k + m and the points are where v
--     agrees with N/A.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.BatchEvaluation {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Empty using (⊥)
open import Level using (_⊔_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there; _─_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mul

Claims : Set c
Claims = List (Carrier × Carrier)

-- A(x) = Πⱼ (x − aⱼ).
vanishing : Claims → Carrier → Carrier
vanishing [] x = 1#
vanishing ((a , _) ∷ cs) x = (x - a) * vanishing cs x

-- N(x) = Σᵢ (p(x) − bᵢ)·Πⱼ≠ᵢ (x − aⱼ), by Horner-like recursion.
numerator : (Carrier → Carrier) → Claims → Carrier → Carrier
numerator p [] x = 0#
numerator p ((a , b) ∷ cs) x = (p x - b) * vanishing cs x + (x - a) * numerator p cs x

private
  self : ∀ a → a - a ≈ 0#
  self a = -‿inverseʳ a

  kill : ∀ u v → u + 0# * v ≈ u
  kill u v = trans (+-cong refl (zeroˡ v)) (+-identityʳ u)

-- A vanishes at every claimed point.
vanishing-root : ∀ (cs : Claims) {q} → Any (λ c′ → c′ ≡ q) cs → vanishing cs (proj₁ q) ≈ 0#
vanishing-root ((a , b) ∷ cs) (here Eq.refl) = trans (*-cong (self a) refl) (zeroˡ _)
vanishing-root ((a , b) ∷ cs) {q} (there m) = trans (*-cong refl (vanishing-root cs m)) (zeroʳ _)

-- N(aℓ) = (p(aℓ) − bℓ)·Πⱼ≠ℓ (aℓ − aⱼ).
numerator-at : ∀ p (cs : Claims) {q} (m : Any (λ c′ → c′ ≡ q) cs) →
  numerator p cs (proj₁ q) ≈ (p (proj₁ q) - proj₂ q) * vanishing (cs ─ m) (proj₁ q)
numerator-at p ((a , b) ∷ cs) (here Eq.refl) = trans (+-cong refl (*-cong (self a) refl)) (kill _ _)
numerator-at p ((a , b) ∷ cs) {q} (there m) = begin
  (p x - b) * vanishing cs x + (x - a) * numerator p cs x
    ≈⟨ +-cong (trans (*-cong refl (vanishing-root cs m)) (zeroʳ _)) (*-cong refl (numerator-at p cs m)) ⟩
  0# + (x - a) * ((p x - proj₂ q) * vanishing (cs ─ m) x)
    ≈⟨ trans (+-identityˡ _) (Mul.x∙yz≈y∙xz (x - a) _ _) ⟩
  (p x - proj₂ q) * ((x - a) * vanishing (cs ─ m) x) ∎
  where x = proj₁ q

------------------------------------------------------------------------
-- Soundness.

-- The claimed points are pairwise distinct: no two differ by zero.
data Distinct : Claims → Set (c ⊔ ℓ) where
  [] : Distinct []
  _∷_ : ∀ {a b cs} → All (λ c′ → a - proj₁ c′ ≈ 0# → ⊥) cs → Distinct cs → Distinct ((a , b) ∷ cs)

module Sound (nontrivial : 1# ≈ 0# → ⊥)
             (no-zero-divisors : ∀ u v → u * v ≈ 0# → u ≈ 0# ⊎ v ≈ 0#) where

  private
    -- x − a ≈ 0 forces a − x ≈ 0.
    flip : ∀ x a → x - a ≈ 0# → a - x ≈ 0#
    flip x a e = trans (+-cong refl (-‿cong x≈a)) (self a)
      where
      x≈a : x ≈ a
      x≈a = begin
        x               ≈⟨ sym (+-identityʳ x) ⟩
        x + 0#          ≈⟨ +-cong refl (sym (-‿inverseˡ a)) ⟩
        x + (- a + a)   ≈⟨ sym (+-assoc x (- a) a) ⟩
        (x - a) + a     ≈⟨ +-cong e refl ⟩
        0# + a          ≈⟨ +-identityˡ a ⟩
        a ∎

    lookup : ∀ {P : Carrier × Carrier → Set ℓ} {cs : Claims} {q} → All P cs → Any (λ c′ → c′ ≡ q) cs → P q
    lookup (px ∷ _) (here Eq.refl) = px
    lookup (_ ∷ ps) (there m) = lookup ps m

    -- The claimed point aℓ differs from every other aⱼ.
    others : ∀ {cs : Claims} → Distinct cs → ∀ {q : Carrier × Carrier} (m : Any (λ c′ → c′ ≡ q) cs) →
      All (λ c′ → proj₁ q - proj₁ c′ ≈ 0# → ⊥) (cs ─ m)
    others (ds ∷ _) (here Eq.refl) = ds
    others {(a , b) ∷ cs} (ds ∷ d) {q} (there m) = (λ e → lookup ds m (flip (proj₁ q) a e)) ∷ others d m

    -- Πⱼ (x − aⱼ) ≠ 0 when x differs from every aⱼ.
    nonzero : ∀ x (cs : Claims) → All (λ c′ → x - proj₁ c′ ≈ 0# → ⊥) cs → vanishing cs x ≈ 0# → ⊥
    nonzero x [] [] one = nontrivial one
    nonzero x ((a , b) ∷ cs) (d ∷ ds) z with no-zero-divisors _ _ z
    ... | inj₁ e = d e
    ... | inj₂ e = nonzero x cs ds e

    -- u − b ≈ 0 forces u ≈ b.
    settle : ∀ u b → u - b ≈ 0# → u ≈ b
    settle u b e = sym (trans (sym (+-identityˡ b)) (trans (+-cong (sym e) refl)
      (trans (+-assoc u (- b) b) (trans (+-cong refl (-‿inverseˡ b)) (+-identityʳ u)))))

  -- Every claim holds once N = v·A pointwise.
  sound : ∀ (p v : Carrier → Carrier) (cs : Claims) → Distinct cs → (∀ x → numerator p cs x ≈ v x * vanishing cs x) →
    ∀ {q : Carrier × Carrier} (m : Any (λ c′ → c′ ≡ q) cs) → p (proj₁ q) ≈ proj₂ q
  sound p v cs d identity {q} m with no-zero-divisors _ _ product
    where
    x = proj₁ q
    product : (p x - proj₂ q) * vanishing (cs ─ m) x ≈ 0#
    product = begin
      (p x - proj₂ q) * vanishing (cs ─ m) x ≈⟨ sym (numerator-at p cs m) ⟩
      numerator p cs x                       ≈⟨ identity x ⟩
      v x * vanishing cs x                   ≈⟨ *-cong refl (vanishing-root cs m) ⟩
      v x * 0#                               ≈⟨ zeroʳ (v x) ⟩
      0# ∎
  ... | inj₁ e = settle (p (proj₁ q)) (proj₂ q) e
  ... | inj₂ e with () ← nonzero (proj₁ q) (cs ─ m) (others d m) e

------------------------------------------------------------------------
-- From agreement on many points to every claim.

-- `zero?` decides a ≈ 0: the root bound only refutes ¬ Zero g, and
-- deciding Zero g turns that into Zero g constructively.
module Agreement (nontrivial : 1# ≈ 0# → ⊥)
                 (no-zero-divisors : ∀ u v → u * v ≈ 0# → u ≈ 0# ⊎ v ≈ 0#)
                 (zero? : ∀ a → Dec (a ≈ 0#)) where
  open import Data.Product.Base using (_,_)
  open import Data.Nat.Base using (ℕ; _<_)
  open import Data.List.Base using (length)
  open import Data.Nat.Properties using (<⇒≱)
  import Polynomial.Roots R as Roots
  open Roots using (Zero; zero-evaluates)
  open Roots.IntegralDomain no-zero-divisors using (roots-bound)
  import Polynomial.Dense R as Dense
  open Dense using (Poly; eval)
  open Sound nontrivial no-zero-divisors using (sound)

  private
    settle : ∀ u w → u - w ≈ 0# → u ≈ w
    settle u w e = sym (trans (sym (+-identityˡ w)) (trans (+-cong (sym e) refl)
      (trans (+-assoc u (- w) w) (trans (+-cong refl (-‿inverseˡ w)) (+-identityʳ u)))))

  -- If g = N − v·A has degree ≤ D and vanishes at more than D distinct
  -- points (where v agrees with N/A), every claim holds.
  agreement-sound : ∀ (p v : Carrier → Carrier) (cs : Claims) → Distinct cs →
    ∀ {D} (g : Poly D) → (∀ x → eval g x ≈ numerator p cs x - v x * vanishing cs x) →
    (S : List Carrier) → Roots.Distinct S → All (λ x → eval g x ≈ 0#) S → D < length S →
    ∀ {q : Carrier × Carrier} (m : Any (λ c′ → c′ ≡ q) cs) → p (proj₁ q) ≈ proj₂ q
  agreement-sound p v cs d g represents S distinct roots large =
    sound p v cs d (λ x → settle _ _ (trans (sym (represents x)) (zero-evaluates g g-zero x)))
    where
    zero-dec : ∀ {n} (h : Poly n) → Dec (Zero h)
    zero-dec (Dense.con a) = zero? a
    zero-dec (a Dense.▹ h) with zero? a | zero-dec h
    ... | yes a0 | yes h0 = yes (a0 , h0)
    ... | no a≠0 | _ = no (λ (a0 , _) → a≠0 a0)
    ... | yes _ | no h≠0 = no (λ (_ , h0) → h≠0 h0)

    g-zero : Zero g
    g-zero with zero-dec g
    ... | yes z = z
    ... | no nonzero with () ← <⇒≱ large (roots-bound g nonzero S distinct roots)
