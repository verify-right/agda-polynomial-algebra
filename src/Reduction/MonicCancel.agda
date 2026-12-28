{-# OPTIONS --safe --without-K #-}
-- Monic cancellation and uniqueness of the bounded remainder, for arbitrary quotients.
--   * `cancel`: H monic of degree p and deg (D·H) < p  ⇒  D = 0;
--   * `remainder-unique`: F = Q·H + R₁ = Q′·H + R₂ with deg R₁, deg R₂ < p  ⇒  R₁ = R₂ (and Q = Q′: `quotient-unique`).
-- Proof of `cancel`: if deg D < m+1 and deg (D·H) < p+m then coeff D m = coeff (D·H) (p+m) = 0 (`lead`);
-- descend from m = length D. Works over any commutative ring; only the leading 1 of H is used.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.MonicCancel {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; 1#; refl; sym; trans; zeroʳ; zeroˡ)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; +-identityʳ to +ᴿ-identityʳ; +-identityˡ to +ᴿ-identityˡ; *-identityʳ to *ᴿ-identityʳ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality as P
open import Data.List.Base using (List; []; _∷_; length)
open import Reduction.LengthBound R using (Lt-length)
open import Polynomial.ListRing R
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Polynomial.UnitNodeInterpolation R using (Lt-+; Lt-cong; Lt-mono)
open import Polynomial.MixedRadixBasis R using (Monic; _,_)
import Polynomial.IntegerSolver polyRing as S
open S using (_:=_; _:+_; _:*_; :-_)
open Monic
import Algebra.Properties.Ring as RP
private module RPr = RP (CommutativeRing.ring R)

private
  -0≈0 : - 0# ≈ 0#
  -0≈0 = trans (sym (CommutativeRing.+-identityˡ R (- 0#))) (CommutativeRing.-‿inverseʳ R 0#)

  Lt-neg : ∀ {n p} → Lt n p → Lt n (-ₚ p)
  Lt-neg {p = p} lt i le = trans (coeff-neg p i) (trans (CommutativeRing.-‿cong R (lt i le)) -0≈0)

  Lt0 : ∀ {p} → Lt 0 p → p ≈ₚ []
  Lt0 lt = coeffs λ i → lt i z≤n

  -- coeff D m = 0 when deg D ≤ m and deg (D·H) < p + m.
  lead : ∀ {p H} → Monic p H → ∀ D m → Lt (suc m) D → Lt (p ℕ.+ m) (D *ₚ H) → coeff D m ≈ 0#
  lead mH [] m _ _ = refl
  lead {p} {H} (lH , one) (a ∷ D) zero ltD lt =
    trans (sym (trans (coeff-*-cons a D H p) (trans (+ᴿ-cong (trans (*ᴿ-cong refl one) (*ᴿ-identityʳ a)) tail0) (+ᴿ-identityʳ a))))
          (lt p (NP.≤-reflexive (NP.+-identityʳ p)))
    where
    D0 : D ≈ₚ []
    D0 = coeffs λ i → ltD (suc i) (s≤s z≤n)
    tail0 : coeff (0# ∷ D *ₚ H) p ≈ 0#
    tail0 = tailZ p
      where
      tailZ : ∀ k → coeff (0# ∷ D *ₚ H) k ≈ 0#
      tailZ zero = refl
      tailZ (suc k) = at (zero-* H D0) k
  lead {p} {H} mH@(lH , one) (a ∷ D) (suc m) ltD lt = lead mH D m (λ i le → ltD (suc i) (s≤s le)) lt′
    where
    lt′ : Lt (p ℕ.+ m) (D *ₚ H)
    lt′ i le = trans (sym (trans (+ᴿ-cong (trans (*ᴿ-cong refl (lH (suc i) (s≤s (NP.≤-trans (NP.m≤m+n p m) le)))) (zeroʳ a)) refl) (+ᴿ-identityˡ _)))
               (trans (sym (coeff-*-cons a D H (suc i))) (lt (suc i) (NP.≤-trans (NP.≤-reflexive (NP.+-suc p m)) (s≤s le))))

  descend : ∀ {p H} → Monic p H → ∀ D m → Lt m D → Lt p (D *ₚ H) → Lt 0 D
  descend mH D zero ltD lt = ltD
  descend {p} {H} mH D (suc m) ltD lt = descend mH D m ltm lt
    where
    ltm : Lt m D
    ltm i le with NP.m≤n⇒m<n∨m≡n le
    ... | inj₁ m<i = ltD i m<i
    ... | inj₂ P.refl = lead mH D m ltD (Lt-mono {p = D *ₚ H} (NP.m≤m+n p m) lt)

cancel : ∀ {p H} → Monic p H → ∀ D → Lt p (D *ₚ H) → D ≈ₚ []
cancel mH D lt = Lt0 (descend mH D (length D) (Lt-length D) lt)

module _ {p H} (mH : Monic p H) {F Q Q′ R₁ R₂ : Poly} (lt₁ : Lt p R₁) (lt₂ : Lt p R₂)
         (e₁ : F ≈ₚ (Q *ₚ H) +ₚ R₁) (e₂ : F ≈ₚ (Q′ *ₚ H) +ₚ R₂) where
  private
    D = Q +ₚ (-ₚ Q′)
    DH : (D *ₚ H) ≈ₚ (R₂ +ₚ (-ₚ R₁))
    DH = ≈-trans (S.solve 5 (λ q q′ h r₁ r₂ → (q :+ (:- q′)) :* h := ((q :* h :+ r₁) :+ (:- r₁)) :+ (:- ((q′ :* h :+ r₂) :+ (:- r₂)))) ≈-refl Q Q′ H R₁ R₂)
      (≈-trans (+-cong (+-cong (≈-sym e₁) ≈-refl) (neg-cong (+-cong (≈-sym e₂) ≈-refl)))
        (S.solve 3 (λ f r₁ r₂ → (f :+ (:- r₁)) :+ (:- (f :+ (:- r₂))) := r₂ :+ (:- r₁)) ≈-refl F R₁ R₂))
    D0 : D ≈ₚ []
    D0 = cancel mH D (Lt-cong (≈-sym DH) (Lt-+ {p = R₂} {q = -ₚ R₁} lt₂ (Lt-neg {p = R₁} lt₁)))

  remainder-unique : R₁ ≈ₚ R₂
  remainder-unique = ≈-sym (sub-zero R₂ R₁ (≈-trans (≈-sym DH) (zero-* H D0)))

  quotient-unique : Q ≈ₚ Q′
  quotient-unique = sub-zero Q Q′ D0
