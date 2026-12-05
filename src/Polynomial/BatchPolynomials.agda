{-# OPTIONS --safe --cubical-compatible #-}
-- Explicit polynomials for batch evaluation (ePrint 2026/448, §3–4).
-- For claims (a₁, b₁), …, (a_m, b_m) about P of degree ≤ k:
--   * `Aᴾ cs : Poly m` with eval = Πⱼ (x − aⱼ)              (`A-eval`);
--   * `Nᴾ P cs : Poly (k + m)` with eval = N(x)              (`N-eval`).
-- The index of `Poly` is the degree bound, so deg A ≤ m and deg N ≤ k + m
-- hold by construction. For v of degree ≤ K, g = N − v·A has degree
-- ≤ (k + m) ⊔ (K + m), and `sound` concludes every claim from agreement of
-- v with N/A on more than that many distinct points.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.BatchPolynomials {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as N using (ℕ; zero; suc; _⊔_; _<_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.All as All using (All)
open import Relation.Nullary.Decidable using (Dec)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.DenseLaws R
open import Polynomial.BatchEvaluation R using (Claims; vanishing; numerator; Distinct; module Agreement)
import Polynomial.Roots R as Roots

-- X − a.
linear : Carrier → Poly 1
linear a = (- a) ▹ con 1#

linear-eval : ∀ a x → eval (linear a) x ≈ x - a
linear-eval a x = trans (+-cong refl (*-identityʳ x)) (+-comm (- a) x)

Aᴾ : (cs : Claims) → Poly (length cs)
Aᴾ [] = con 1#
Aᴾ ((a , _) ∷ cs) = mulP (linear a) (Aᴾ cs)

A-eval : ∀ cs x → eval (Aᴾ cs) x ≈ vanishing cs x
A-eval [] x = refl
A-eval ((a , _) ∷ cs) x = trans (mul-eval (linear a) (Aᴾ cs) x) (*-cong (linear-eval a x) (A-eval cs x))

private
  le₁ : ∀ k m → k N.+ m N.≤ k N.+ suc m
  le₁ k m = NP.≤-trans (NP.n≤1+n _) (NP.≤-reflexive (Eq.sym (NP.+-suc k m)))
  le₂ : ∀ k m → suc (k N.+ m) N.≤ k N.+ suc m
  le₂ k m = NP.≤-reflexive (Eq.sym (NP.+-suc k m))

Nᴾ : ∀ {k} → Poly k → (cs : Claims) → Poly (k N.+ length cs)
Nᴾ {k} P [] = zeroP (k N.+ 0)
Nᴾ {k} P ((a , b) ∷ cs) =
  addP (pad (le₁ k (length cs)) (mulP (addP P (constant k (- b))) (Aᴾ cs)))
       (pad (le₂ k (length cs)) (mulP (linear a) (Nᴾ P cs)))

N-eval : ∀ {k} (P : Poly k) cs x → eval (Nᴾ P cs) x ≈ numerator (eval P) cs x
N-eval {k} P [] x = zero-eval (k N.+ 0) x
N-eval {k} P ((a , b) ∷ cs) x = begin
  eval (Nᴾ P ((a , b) ∷ cs)) x
    ≈⟨ add-eval (pad (le₁ k (length cs)) (mulP (addP P (constant k (- b))) (Aᴾ cs))) (pad (le₂ k (length cs)) (mulP (linear a) (Nᴾ P cs))) x ⟩
  eval (pad (le₁ k (length cs)) (mulP (addP P (constant k (- b))) (Aᴾ cs))) x + eval (pad (le₂ k (length cs)) (mulP (linear a) (Nᴾ P cs))) x
    ≈⟨ +-cong (pad-eval (le₁ k (length cs)) (mulP (addP P (constant k (- b))) (Aᴾ cs)) x) (pad-eval (le₂ k (length cs)) (mulP (linear a) (Nᴾ P cs)) x) ⟩
  eval (mulP (addP P (constant k (- b))) (Aᴾ cs)) x + eval (mulP (linear a) (Nᴾ P cs)) x
    ≈⟨ +-cong (trans (mul-eval (addP P (constant k (- b))) (Aᴾ cs) x) (*-cong (trans (add-eval P (constant k (- b)) x) (+-cong refl (constant-eval k (- b) x))) (A-eval cs x)))
              (trans (mul-eval (linear a) (Nᴾ P cs) x) (*-cong (linear-eval a x) (N-eval P cs x))) ⟩
  (eval P x - b) * vanishing cs x + (x - a) * numerator (eval P) cs x ∎

-- N − v·A as a polynomial of degree ≤ (k + m) ⊔ (K + m).
gᴾ : ∀ {k K} → Poly k → Poly K → (cs : Claims) → Poly ((k N.+ length cs) ⊔ (K N.+ length cs))
gᴾ P v cs = plusP (Nᴾ P cs) (negP (mulP v (Aᴾ cs)))

g-eval : ∀ {k K} (P : Poly k) (v : Poly K) cs x → eval (gᴾ P v cs) x ≈ numerator (eval P) cs x - eval v x * vanishing cs x
g-eval P v cs x = trans (plus-eval (Nᴾ P cs) (negP (mulP v (Aᴾ cs))) x)
  (+-cong (N-eval P cs x) (trans (neg-eval (mulP v (Aᴾ cs)) x) (-‿cong (trans (mul-eval v (Aᴾ cs) x) (*-cong refl (A-eval cs x))))))

module Sound (nontrivial : 1# ≈ 0# → ⊥)
             (no-zero-divisors : ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
             (zero? : ∀ a → Dec (a ≈ 0#)) where
  open Agreement nontrivial no-zero-divisors zero? using (agreement-sound)

  -- v agrees with N/A (N(z) = v(z)·A(z)) on more than (k + m) ⊔ (K + m)
  -- distinct points ⇒ every claim P(aᵢ) = bᵢ holds.
  sound : ∀ {k K} (P : Poly k) (v : Poly K) (cs : Claims) → Distinct cs →
    (S : List Carrier) → Roots.Distinct S →
    All (λ z → eval (Nᴾ P cs) z ≈ eval v z * eval (Aᴾ cs) z) S →
    (k N.+ length cs) ⊔ (K N.+ length cs) < length S →
    ∀ {q : Carrier × Carrier} → Any (λ c′ → c′ ≡ q) cs → eval P (proj₁ q) ≈ proj₂ q
  sound P v cs d S distinct agree large =
    agreement-sound (eval P) (eval v) cs d (gᴾ P v cs) (g-eval P v cs) S distinct (All.map root agree) large
    where
    root : ∀ {z} → eval (Nᴾ P cs) z ≈ eval v z * eval (Aᴾ cs) z → eval (gᴾ P v cs) z ≈ 0#
    root {z} e = trans (g-eval P v cs z) (subtract-equal _ _
      (trans (sym (N-eval P cs z)) (trans e (*-cong refl (A-eval cs z)))))

------------------------------------------------------------------------
-- Honest completeness. If every claim holds, Pᵢ = P − bᵢ vanishes at aᵢ,
-- so P − bᵢ = (X − aᵢ)·qᵢ (synthetic division, `Roots.factor-at-root`)
-- and N = A·Σᵢ qᵢ. The honest prover sends v = Σᵢ qᵢ, of degree ≤ k for
-- P of degree ≤ k + 1, and v agrees with N/A everywhere (`complete`).

honest : ∀ {k} → Poly (suc k) → Claims → Poly k
honest {k} P [] = zeroP k
honest {k} P ((a , b) ∷ cs) = addP (quotient (addP P (constant (suc k) (- b))) a) (honest P cs)

complete : ∀ {k} (P : Poly (suc k)) (cs : Claims) → All (λ c′ → eval P (proj₁ c′) ≈ proj₂ c′) cs →
  ∀ x → numerator (eval P) cs x ≈ eval (honest P cs) x * vanishing cs x
complete {k} P [] All.[] x = sym (trans (*-cong (zero-eval k x) refl) (zeroˡ 1#))
complete {k} P ((a , b) ∷ cs) (h All.∷ hs) x = begin
  (eval P x - b) * V + (x - a) * numerator (eval P) cs x
    ≈⟨ +-cong (*-cong factor refl) (*-cong refl (complete P cs hs x)) ⟩
  ((x - a) * q) * V + (x - a) * (H * V)
    ≈⟨ arrange ⟩
  (q + H) * ((x - a) * V)
    ≈⟨ *-cong (sym (add-eval (quotient Pb a) (honest P cs) x)) refl ⟩
  eval (honest P ((a , b) ∷ cs)) x * vanishing ((a , b) ∷ cs) x ∎
  where
  Pb = addP P (constant (suc k) (- b))
  V = vanishing cs x
  q = eval (quotient Pb a) x
  H = eval (honest P cs) x
  Pb-eval : ∀ y → eval Pb y ≈ eval P y - b
  Pb-eval y = trans (add-eval P _ y) (+-cong refl (constant-eval (suc k) (- b) y))
  factor : eval P x - b ≈ (x - a) * q
  factor = trans (sym (Pb-eval x)) (Roots.factor-at-root Pb a x (trans (Pb-eval a) (subtract-equal _ _ h)))
  arrange : ((x - a) * q) * V + (x - a) * (H * V) ≈ (q + H) * ((x - a) * V)
  arrange = begin
    ((x - a) * q) * V + (x - a) * (H * V)  ≈⟨ +-cong (trans (*-assoc _ q V) (Mul.x∙yz≈y∙xz (x - a) q V)) (Mul.x∙yz≈y∙xz (x - a) H V) ⟩
    q * ((x - a) * V) + H * ((x - a) * V)  ≈⟨ sym (distribʳ ((x - a) * V) q H) ⟩
    (q + H) * ((x - a) * V) ∎

------------------------------------------------------------------------
-- Probabilistic soundness, as a root count. If some claim is false, the
-- verifier's check N(z) = v(z)·A(z) holds on at most (k + m) ⊔ (K + m)
-- distinct points z, for every v the prover may send (`accepting`). For z
-- uniform on a set of size F, acceptance has probability ≤ ((k + m) ⊔
-- (K + m))/F (2026/448, Theorem 4.2; here with a single query point).

module Count (no-zero-divisors : ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#) where
  import Polynomial.BatchEvaluation R as BE
  open Roots.IntegralDomain no-zero-divisors using (roots-bound)
  open import Data.Nat.Base using (_≤_)

  accepting : ∀ (nontrivial : 1# ≈ 0# → ⊥) {k K} (P : Poly k) (v : Poly K) (cs : Claims) → Distinct cs →
    ∀ {q : Carrier × Carrier} → Any (λ c′ → c′ ≡ q) cs → (eval P (proj₁ q) ≈ proj₂ q → ⊥) →
    (S : List Carrier) → Roots.Distinct S → All (λ z → eval (Nᴾ P cs) z ≈ eval v z * eval (Aᴾ cs) z) S →
    length S ≤ (k N.+ length cs) ⊔ (K N.+ length cs)
  accepting nontrivial P v cs d m false S distinct agree =
    roots-bound (gᴾ P v cs) nonzero S distinct (All.map root agree)
    where
    open BE.Sound nontrivial no-zero-divisors using (sound)
    root : ∀ {z} → eval (Nᴾ P cs) z ≈ eval v z * eval (Aᴾ cs) z → eval (gᴾ P v cs) z ≈ 0#
    root {z} e = trans (g-eval P v cs z) (subtract-equal _ _
      (trans (sym (N-eval P cs z)) (trans e (*-cong refl (A-eval cs z)))))
    settle : ∀ u w → u - w ≈ 0# → u ≈ w
    settle u w e = sym (trans (sym (+-identityˡ w)) (trans (+-cong (sym e) refl)
      (trans (+-assoc u (- w) w) (trans (+-cong refl (-‿inverseˡ w)) (+-identityʳ u)))))
    nonzero : Roots.Zero (gᴾ P v cs) → ⊥
    nonzero z = false (sound (eval P) (eval v) cs d
      (λ x → settle _ _ (trans (sym (g-eval P v cs x)) (Roots.zero-evaluates (gᴾ P v cs) z x))) m)
