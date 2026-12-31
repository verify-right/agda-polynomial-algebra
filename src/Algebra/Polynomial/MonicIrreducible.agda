{-# OPTIONS --safe --without-K #-}

-- Irreducibility of the monic polynomials of each degree as a 0/1 indicator, and basic facts about
-- monic irreducible factors: degree of associated factors, powers of monic polynomials.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃; Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)

module Algebra.Polynomial.MonicIrreducible {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {q : ℕ} (to : A → Fin q) (from : Fin q → A)
  (from-to : ∀ a → from (to a) ≡ a)
  (to-from : ∀ i → to (from i) ≡ i)
  where


open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isField _≟_ as Deg
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
open import Algebra.Polynomial.MonicCount isField _≟_ inverse
open import Algebra.Polynomial.MonicFactor isField _≟_ inverse nontrivial
open Search to from from-to
open import Algebra.Polynomial.MonicPower isField _≟_ inverse nontrivial to from from-to
open import Algebra.Polynomial.MonicMultiples isField _≟_ inverse nontrivial to from from-to to-from
open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _^_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Data.Nat.Properties as ℕP

------------------------------------------------------------------------
-- Irreducibility indicator of monicAt (suc e) i.

-- 1 when the search finds no proper monic divisor, 0 otherwise.
not-ind : ∀ {Q : Set} → Dec Q → ℕ
not-ind (yes _) = 0
not-ind (no _) = 1

-- Irreducibility of monicAt is decided by `search`.
not-irr : ∀ {P k} → MF.Irreducible P k → ¬ (Σ ℕ (λ δ → (suc δ ≤ k) × Witness P δ))
not-irr {P} {k} I (δ , le , j , d) with MF.Irreducible.divisors I d (monic-degree (monicAt-of (suc δ) j))
... | inj₁ ()
... | inj₂ eq = ℕP.<⇒≱ (ℕP.n<1+n k) (subst (λ x → x ≤ k) eq le)


irrInd-true : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → not-ind (search (monicAt (suc e) i) e) ≡ 1
irrInd-true e i I with search (monicAt (suc e) i) e
... | yes w = ⊥-elim (not-irr I w)
... | no _ = refl

irrInd-irr : ∀ e i → not-ind (search (monicAt (suc e) i) e) ≡ 1 → MF.Irreducible (monicAt (suc e) i) e
irrInd-irr e i eq with search (monicAt (suc e) i) e
... | yes _ = ⊥-elim (ℕP.0≢1+n eq)
... | no ¬w = irreducible-of (monicAt-of (suc e) i) ¬w

-- Irreducibility is invariant under ≈ₚ.
irr-cong : ∀ {P k Q} → MF.Irreducible P k → P ≈ₚ Q → MF.Irreducible Q k
irr-cong {P} {k} {Q} I e = record { f-degree = degree-cong e (MF.Irreducible.f-degree I)
  ; divisors = λ d G → MF.Irreducible.divisors I (∣-resp (≈-sym e) d) G }

------------------------------------------------------------------------
-- Monic irreducible factors.

-- The degree of a monic irreducible factor (degree suc k has k).
deg-of : MonicIrr → ℕ
deg-of (factor-of {k = k} _ _) = k

-- If a monic irreducible P divides a monic irreducible factor x, both have the same degree.
assoc-deg : ∀ {P k} (I : MF.Irreducible P k) (M : MonicOf P (suc k)) (x : MonicIrr) →
  P ∣ poly-of x → k ≡ deg-of x
assoc-deg {P} {k} I M (factor-of {k = k′} J N) d =
  sym (ℕP.suc-injective (degree-unique (degree-cong e (MF.Irreducible.f-degree J)) (monic-degree M)))
  where
  e : poly-of (factor-of J N) ≈ₚ P
  e = assoc-MI I M (factor-of J N) d

-- Powers of a monic polynomial are monic.
pow-monic : ∀ {P d} → MonicOf P d → ∀ j → MonicOf (pow P j) (j ℕ.* d)
pow-monic M zero = monic-of-degree refl λ { zero () ; (suc _) _ → refl }
pow-monic {P} {d} M (suc j) = monic-* M (pow-monic M j)
