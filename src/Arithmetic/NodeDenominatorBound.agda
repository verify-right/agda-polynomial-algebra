{-# OPTIONS --safe --without-K #-}
-- Denominator budget of interpolation nodes (pure arithmetic on ℕ; imports no ATG module).
--
-- Base p = q + 2.  `L f n` is Legendre's sum ⌊n/p⌋ + ⌊n/p²⌋ + … computed with fuel f; for p prime and
-- n ≤ f it equals v_p(n!) (Legendre, Essai sur la théorie des nombres, 2nd ed., 1808, p. 10;
-- agda-math theorem-index branch `NumberTheory.LegendreExact.legendre-exact`).  `S f n` is the
-- base-p digit sum.  For n ≤ f:
--   (p − 1)·L f n + S f n = n                          (`legendre-digits`)
--   L f m ≤ L f n  for m ≤ n                           (`L-mono`)
--   L f a + L f b ≤ L f (a + b)  for a + b ≤ f         (`L-superadditive`; p-part of C(a+b,a) is ≥ 1)
-- and for l ≤ h ≤ f
--   (p − 1)·(h + L f l + L f (h − l)) ≤ p·h            (`node-budget`).
-- No primality is needed for these inequalities.
open import Data.Nat.Base using (ℕ)
module Arithmetic.NodeDenominatorBound (q : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m/n<m; m/n*n≤m; m*n/n≡m; /-monoˡ-≤)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)

p : ℕ
p = suc (suc q)

L S : ℕ → ℕ → ℕ
L zero n = 0
L (suc f) n = n / p + L f (n / p)
S zero n = 0
S (suc f) n = n % p + S f (n / p)

private
  shrink : ∀ {n f} → n ≤ suc f → n / p ≤ f
  shrink {zero} h = z≤n
  shrink {suc n} {f} h = ≤-pred (≤-trans (m/n<m (suc n) p (s≤s (s≤s z≤n))) h)

legendre-digits : ∀ f n → n ≤ f → suc q * L f n + S f n ≡ n
legendre-digits zero zero _ = trans (+-identityʳ _) (*-zeroʳ (suc q))
legendre-digits (suc f) n n≤ = begin
  suc q * (n / p + L f (n / p)) + (n % p + S f (n / p))
    ≡⟨ arr (n / p) (L f (n / p)) (n % p) (S f (n / p)) ⟩
  (suc q * (n / p) + n % p) + (suc q * L f (n / p) + S f (n / p))
    ≡⟨ cong (suc q * (n / p) + n % p +_) (legendre-digits f (n / p) (shrink n≤)) ⟩
  suc q * (n / p) + n % p + n / p
    ≡⟨ arr2 (n / p) (n % p) ⟩
  n % p + n / p * p
    ≡⟨ sym (m≡m%n+[m/n]*n n p) ⟩
  n ∎
  where
  open ≡-Reasoning
  arr : ∀ a l r s → suc q * (a + l) + (r + s) ≡ (suc q * a + r) + (suc q * l + s)
  arr = solve-∀
  arr2 : ∀ a r → suc q * a + r + a ≡ r + a * (suc (suc q))
  arr2 = solve-∀

private
  -- ⌊a/p⌋ + ⌊b/p⌋ ≤ ⌊(a+b)/p⌋.
  div-super : ∀ a b → a / p + b / p ≤ (a + b) / p
  div-super a b = begin
    a / p + b / p            ≡⟨ sym (m*n/n≡m (a / p + b / p) p) ⟩
    (a / p + b / p) * p / p  ≤⟨ /-monoˡ-≤ p (subst (_≤ a + b) (sym (*-distribʳ-+ p (a / p) (b / p)))
                                  (+-mono-≤ (m/n*n≤m a p) (m/n*n≤m b p))) ⟩
    (a + b) / p ∎
    where open ≤-Reasoning

  div-mono : ∀ {m n} → m ≤ n → m / p ≤ n / p
  div-mono = /-monoˡ-≤ p

L-mono : ∀ f {m n} → m ≤ n → L f m ≤ L f n
L-mono zero _ = z≤n
L-mono (suc f) m≤n = +-mono-≤ (div-mono m≤n) (L-mono f (div-mono m≤n))

L-superadditive : ∀ f a b → a + b ≤ f → L f a + L f b ≤ L f (a + b)
L-superadditive zero zero zero _ = z≤n
L-superadditive (suc f) a b ab≤ = begin
  (a / p + L f (a / p)) + (b / p + L f (b / p))
    ≡⟨ arr (a / p) (L f (a / p)) (b / p) (L f (b / p)) ⟩
  (a / p + b / p) + (L f (a / p) + L f (b / p))
    ≤⟨ +-mono-≤ (div-super a b) (≤-trans (L-superadditive f (a / p) (b / p) (≤-trans (div-super a b) (shrink ab≤)))
                                        (L-mono f (div-super a b))) ⟩
  (a + b) / p + L f ((a + b) / p) ∎
  where
  open ≤-Reasoning
  arr : ∀ w x y z → (w + x) + (y + z) ≡ (w + y) + (x + z)
  arr = solve-∀

-- (p − 1)·(h + v(l) + v(h−l)) ≤ p·h for l ≤ h ≤ f.
node-budget : ∀ f h l → h ≤ f → l ≤ h → suc q * (h + (L f l + L f (h ∸ l))) ≤ p * h
node-budget f h l h≤f l≤h = begin
  suc q * (h + k)       ≡⟨ *-distribˡ-+ (suc q) h k ⟩
  suc q * h + suc q * k ≤⟨ +-monoʳ-≤ (suc q * h) (≤-trans (*-monoʳ-≤ (suc q) k≤) lem) ⟩
  suc q * h + h         ≡⟨ +-comm (suc q * h) h ⟩
  h + suc q * h         ≡⟨ cong (_+ suc q * h) (sym (*-identityˡ h)) ⟩
  1 * h + suc q * h     ≡⟨ sym (*-distribʳ-+ h 1 (suc q)) ⟩
  p * h ∎
  where
  open ≤-Reasoning
  k = L f l + L f (h ∸ l)
  k≤ : k ≤ L f h
  k≤ = subst (λ x → k ≤ L f x) (m+[n∸m]≡n l≤h) (L-superadditive f l (h ∸ l) (subst (_≤ f) (sym (m+[n∸m]≡n l≤h)) h≤f))
  lem : suc q * L f h ≤ h
  lem = subst (suc q * L f h ≤_) (legendre-digits f h h≤f) (m≤m+n (suc q * L f h) (S f h))
