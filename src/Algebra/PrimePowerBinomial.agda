{-# OPTIONS --safe --without-K #-}
-- Divisibility of the binomial coefficients C(pᵉ, k), p prime.
--
-- Write k = pᵃ·u with p ∤ u. Then
--   * `prime-power-divides-choose`: p^(e ∸ a) ∣ C(pᵉ, k), for every such k;
--   * `prime-divides-choose`: p ∣ C(pᵉ, k) if also k < pᵉ.
-- Example: 4 ∣ C(8, 2) = 28, since 2 = 2¹·1 and 3 ∸ 1 = 2.
--
-- Proof. Absorption, k·C(N, k) = N·C(N − 1, k − 1), with N = pᵉ gives
-- pᵃ·(u·C(N, k)) = pᵃ·(p^(e ∸ a)·C(N − 1, k − 1)) for a ≤ e. Cancel pᵃ, and
-- then u, which is prime to p (`prime-power-cancel`). For a ≥ e the
-- divisor is 1.
--
-- The factorization of k is an argument, so no module on valuations is
-- needed; `NumberTheory.Valuation.factorize` (agda-number-theory) finds it.
-- By Kummer's theorem p^(e ∸ a) is the exact power for 0 < k ≤ pᵉ; that is
-- not proved here.
-- References: E. E. Kummer, J. reine angew. Math. 44 (1852), 93–146;
-- Mathlib `Nat.Prime.dvd_choose_pow` (Mathlib/Data/Nat/Choose/Dvd.lean).
module Algebra.PrimePowerBinomial where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Combinatorics using (_C_)
open import Data.Nat.Divisibility using (_∣_; divides; 1∣_; m∣m*n; ∣-trans; *-cancelˡ-∣; *-monoʳ-∣; _∣0)
open import Data.Nat.Primality using (Prime; euclidsLemma; prime⇒nonZero)
import Data.Integer.Properties as ℤP
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Function.Base using (id)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality
open import Algebra.Frobenius ℤP.+-*-commutativeRing using (absorption)

-- A factor prime to p can be cancelled from a multiple of pᵈ.
prime-power-cancel : ∀ {p} → Prime p → ∀ d {u c} → ¬ p ∣ u → p ^ d ∣ u * c → p ^ d ∣ c
prime-power-cancel pr zero _ _ = 1∣ _
prime-power-cancel {p} pr (suc d) {u} {c} p∤u h =
  step ([ (λ p∣u → ⊥-elim (p∤u p∣u)) , id ]′ (euclidsLemma u c pr (∣-trans (m∣m*n (p ^ d)) h)))
  where
  step : p ∣ c → p ^ suc d ∣ c
  step (divides c′ c≡) = subst (p ^ suc d ∣_) (sym c≡p*c′) (*-monoʳ-∣ p (prime-power-cancel pr d p∤u
    (*-cancelˡ-∣ p {{prime⇒nonZero pr}} (subst (p ^ suc d ∣_) moved h))))
    where
    c≡p*c′ : c ≡ p * c′
    c≡p*c′ = trans c≡ (*-comm c′ p)
    moved : u * c ≡ p * (u * c′)
    moved = begin
      u * c        ≡⟨ cong (u *_) c≡p*c′ ⟩
      u * (p * c′) ≡⟨ sym (*-assoc u p c′) ⟩
      u * p * c′   ≡⟨ cong (_* c′) (*-comm u p) ⟩
      p * u * c′   ≡⟨ *-assoc p u c′ ⟩
      p * (u * c′) ∎
      where open ≡-Reasoning

module _ {p} (pr : Prime p) where
  private instance
    p≢0 : NonZero p
    p≢0 = prime⇒nonZero pr

  -- p ∤ u makes u, and so pᵃ·u, positive.
  private
    unit≢0 : ∀ {u} → ¬ p ∣ u → NonZero u
    unit≢0 p∤u = ≢-nonZero λ u≡0 → p∤u (subst (p ∣_) (sym u≡0) (p ∣0))

  prime-power-divides-choose : ∀ e a {k u} → k ≡ p ^ a * u → ¬ p ∣ u → p ^ (e ∸ a) ∣ (p ^ e) C k
  prime-power-divides-choose e a {zero} {u} k≡ p∤u =
    ⊥-elim (≢-nonZero⁻¹ (p ^ a * u) {{m*n≢0 (p ^ a) u {{m^n≢0 p a}} {{unit≢0 p∤u}}}} (sym k≡))
  prime-power-divides-choose e a {suc j} {u} k≡ p∤u = [ small , large ]′ (≤-total a e)
    where
    large : e ≤ a → p ^ (e ∸ a) ∣ (p ^ e) C suc j
    large e≤a = subst (λ d → p ^ d ∣ (p ^ e) C suc j) (sym (m≤n⇒m∸n≡0 e≤a)) (1∣ _)

    -- N stands for pᵉ, so that C(pᵉ, k) is not unfolded.
    go : ∀ N → N ≡ p ^ e → a ≤ e → p ^ (e ∸ a) ∣ N C suc j
    go zero N≡ _ = ⊥-elim (≢-nonZero⁻¹ (p ^ e) {{m^n≢0 p e}} (sym N≡))
    go (suc n) N≡ a≤e = prime-power-cancel pr (e ∸ a) p∤u
      (subst (p ^ (e ∸ a) ∣_) (sym cancelled) (m∣m*n (n C j)))
      where
      open ≡-Reasoning
      cancelled : u * (suc n C suc j) ≡ p ^ (e ∸ a) * (n C j)
      cancelled = *-cancelˡ-≡ _ _ (p ^ a) {{m^n≢0 p a}} (begin
        p ^ a * (u * (suc n C suc j))     ≡⟨ sym (*-assoc (p ^ a) u _) ⟩
        p ^ a * u * (suc n C suc j)       ≡⟨ cong (_* (suc n C suc j)) (sym k≡) ⟩
        suc j * (suc n C suc j)           ≡⟨ absorption n j ⟩
        suc n * (n C j)                   ≡⟨ cong (_* (n C j)) (trans N≡ (trans (cong (p ^_) (sym (m+[n∸m]≡n a≤e))) (^-distribˡ-+-* p a (e ∸ a)))) ⟩
        p ^ a * p ^ (e ∸ a) * (n C j)     ≡⟨ *-assoc (p ^ a) _ _ ⟩
        p ^ a * (p ^ (e ∸ a) * (n C j))   ∎)

    small : a ≤ e → p ^ (e ∸ a) ∣ (p ^ e) C suc j
    small = go (p ^ e) refl

  prime-divides-choose : ∀ e a {k u} → k ≡ p ^ a * u → ¬ p ∣ u → k < p ^ e → p ∣ (p ^ e) C k
  prime-divides-choose e a {k} {u} k≡ p∤u k<N =
    ∣-trans (p∣p^ (m<n⇒0<n∸m a<e)) (prime-power-divides-choose e a k≡ p∤u)
    where
    p∣p^ : ∀ {d} → 0 < d → p ∣ p ^ d
    p∣p^ {suc d} _ = m∣m*n (p ^ d)
    a<e : a < e
    a<e = ≰⇒> λ e≤a → <⇒≱ k<N (≤-trans (^-monoʳ-≤ p e≤a)
      (≤-trans (m≤m*n (p ^ a) u {{unit≢0 p∤u}}) (≤-reflexive (sym k≡))))
