{-# OPTIONS --safe --without-K #-}
-- Laws of the remainder modulo G^r (G ∈ R[X] monic of degree d), all derived from
-- uniqueness of the bounded remainder (`Reduction.MonicCancel.remainder-unique`):
--   `remainder-cong` (respects ≈ₚ), `remainder-+` and `remainder-·` (R-linear),
--   `remainder-idem` (fixes every F of degree < r·d), hence remainder ∘ remainder = remainder,
--   `remainder-kill` (multiples of G^r reduce to 0).
open import Algebra.Bundles using (CommutativeRing)
module Reduction.RemainderLaws {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; refl)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
import Relation.Binary.PropositionalEquality as P
open import Reduction.LengthBound R using (Lt-length)
open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (pow)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Polynomial.UnitNodeInterpolation R using (Lt-+; Lt-·)
open import Polynomial.MixedRadixBasis R using (Monic)
open import Reduction.MonicPower R using (Monic-pow)
open import Reduction.MonicCancel R using (remainder-unique)
open import Reduction.PowerRemainder R using (remainder; quotient; power-ideal; power-bounded)
import Polynomial.IntegerSolver polyRing as S
open S using (_:=_; _:+_; _:*_)

private
  const-· : ∀ a p → (const a *ₚ p) ≈ₚ (a · p)
  const-· a p = ≈-trans (*-comm (const a) p) (*-const p a)

module _ {d : ℕ} (G : Poly) (monicG : Monic d G) (r : ℕ) where
  private
    rem quo : Poly → Poly
    rem = remainder G monicG r
    quo = quotient G monicG r
    H : Poly
    H = pow G r
    ideal : ∀ F → F ≈ₚ ((quo F *ₚ H) +ₚ rem F)
    ideal = power-ideal G monicG r
    bnd : ∀ F → length (rem F) P.≡ r ℕ.* d
    bnd = power-bounded G monicG r
    mH : Monic (r ℕ.* d) H
    mH = Monic-pow monicG r
    lt : ∀ F → Lt (r ℕ.* d) (rem F)
    lt F = P.subst (λ k → Lt k (rem F)) (bnd F) (Lt-length (rem F))

  remainder-cong : ∀ {F F′} → F ≈ₚ F′ → rem F ≈ₚ rem F′
  remainder-cong {F} {F′} e =
    remainder-unique mH {F′} {quo F} {quo F′} {rem F} {rem F′} (lt F) (lt F′) (≈-trans (≈-sym e) (ideal F)) (ideal F′)

  remainder-+ : ∀ F F′ → rem (F +ₚ F′) ≈ₚ (rem F +ₚ rem F′)
  remainder-+ F F′ =
    remainder-unique mH {F +ₚ F′} {quo (F +ₚ F′)} {quo F +ₚ quo F′} {rem (F +ₚ F′)} {rem F +ₚ rem F′} (lt (F +ₚ F′)) (Lt-+ {p = rem F} {q = rem F′} (lt F) (lt F′))
      (ideal (F +ₚ F′))
      (≈-trans (+-cong (ideal F) (ideal F′))
        (S.solve 5 (λ q q′ h x x′ → (q :* h :+ x) :+ (q′ :* h :+ x′) := (q :+ q′) :* h :+ (x :+ x′)) ≈-refl
          (quo F) (quo F′) H (rem F) (rem F′)))

  remainder-· : ∀ a F → rem (a · F) ≈ₚ (a · rem F)
  remainder-· a F =
    remainder-unique mH {a · F} {quo (a · F)} {const a *ₚ quo F} {rem (a · F)} {a · rem F} (lt (a · F)) (Lt-· a {rem F} (lt F))
      (ideal (a · F))
      (≈-trans (≈-sym (const-· a F))
      (≈-trans (*-congʳ (const a) (ideal F))
      (≈-trans (S.solve 4 (λ k q h x → k :* (q :* h :+ x) := (k :* q) :* h :+ k :* x) ≈-refl
                  (const a) (quo F) H (rem F))
               (+-cong ≈-refl (const-· a (rem F))))))

  remainder-idem : ∀ {F} → Lt (r ℕ.* d) F → rem F ≈ₚ F
  remainder-idem {F} ltF = remainder-unique mH {F} {quo F} {[]} {rem F} {F} (lt F) ltF (ideal F) ≈-refl

  remainder-twice : ∀ F → rem (rem F) ≈ₚ rem F
  remainder-twice F = remainder-idem (lt F)

  -- Multiples of G^r reduce to 0.
  remainder-kill : ∀ Q → rem (Q *ₚ H) ≈ₚ []
  remainder-kill Q = ≈-sym (remainder-unique mH {Q *ₚ H} {Q} {quo (Q *ₚ H)} {[]} {rem (Q *ₚ H)}
    (λ i _ → refl) (lt (Q *ₚ H)) (≈-sym (+-identityʳₚ (Q *ₚ H))) (ideal (Q *ₚ H)))
