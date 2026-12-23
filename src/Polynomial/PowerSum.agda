{-# OPTIONS --safe --without-K #-}
-- Power sums over a prime field vanish below degree p − 1, and f(0) = −Σ_{θ≠0} f(θ).
--
-- Setting. R is a commutative ring and ι : ℕ → R enumerates the prime subring: ι 0 = 0, ι (i+1) = ι i + 1, ι p = 0, with ι m
-- invertible for 0 < m < p. (For R = 𝔽_p and ι i = i·1 these are the field axioms of 𝔽_p; for p = 1 the hypotheses on
-- units are empty.) The nodes ι 0, …, ι (p−1) then run over the prime field.
--
-- Results.
--   `power-sum`    S_m := Σ_{i<p} (ι i)^m = 0 for 0 ≤ m < p − 1 (here 0⁰ = 1, so S_0 = p·1 = 0);
--   `sum-poly`     Σ_{i<p} Σ_{k<n} c_k (ι i)^k = 0 for n < p;
--   `sum-eval`     the same for the list polynomial f, Σ_{i<p} f(ι i) = 0 whenever f has fewer than p coefficients;
--   `value-at-0`   f(0) = −Σ_{0<i<p} f(ι i) for such f. This is the identity (13.4) of Kopparty–Moshkovitz–Zuiddam
--                  (Lemma 13.5 setup) for K = 𝔽_p; for general 𝔽_q the same argument needs an enumeration of 𝔽_q.
-- Proof. The shift i ↦ i+1 permutes the nodes, so Σ_i (ι i + 1)^m = Σ_i (ι i)^m. Expanding by the binomial theorem gives
-- Σ_{k<m} C(m,k) S_k = 0. If S_k = 0 for k < m − 1 this leaves m·S_{m−1} = 0, and m is invertible for 0 < m < p.
-- The usual proof of Σ_{x∈𝔽_q} x^m = 0 (0 < m < q − 1) picks a generator of 𝔽_q^×; the induction above avoids it.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_)
open import Data.Product.Base using (Σ; _,_)
module Polynomial.PowerSum {c ℓ} (R : CommutativeRing c ℓ)
  (p : ℕ) (ι : ℕ → CommutativeRing.Carrier R)
  (open CommutativeRing R)
  (ι0 : ι 0 ≈ 0#) (ιsuc : ∀ i → ι (suc i) ≈ ι i + 1#) (ιp : ι p ≈ 0#)
  (unit : ∀ m → 0 < m → m < p → Σ Carrier (λ y → ι m * y ≈ 1#)) where

open import Polynomial.BoundedSum R using (sumN; sumN-cong; sumN-zero; sumN-+; sumN-scale; sumN-swap; sumN-head)
open import Polynomial.FinSum R using (sum≈sumN)
open import Polynomial.ListRing R using (Poly; eval; coeff)
import Polynomial.IntegerSolver R as Sol
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Combinatorics using (_C_; nCn≡1; nCk≡nC[n∸k]; nC1≡n)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-congˡ)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-assoc-*)
open import Algebra.Properties.CommutativeSemiring.Binomial commutativeSemiring using (theorem; binomialTerm; binomialExpansion)
open import Data.Nat.Base using (_∸_; pred)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.Reasoning.Setoid setoid

private
  -- n·a = ι n · a
  ×-ι : ∀ n a → n × a ≈ ι n * a
  ×-ι zero a = sym (trans (*-cong ι0 refl) (zeroˡ a))
  ×-ι (suc n) a = begin
    a + n × a            ≈⟨ +-cong (sym (*-identityˡ a)) (×-ι n a) ⟩
    1# * a + ι n * a     ≈⟨ +-comm _ _ ⟩
    ι n * a + 1# * a     ≈⟨ sym (distribʳ a (ι n) 1#) ⟩
    (ι n + 1#) * a       ≈⟨ *-cong (sym (ιsuc n)) refl ⟩
    ι (suc n) * a        ∎

  1^ : ∀ j → 1# ^ j ≈ 1#
  1^ zero = refl
  1^ (suc j) = trans (*-cong refl (1^ j)) (*-identityˡ 1#)

  cancelʳ : ∀ {a b d} → a + d ≈ b + d → a ≈ b
  cancelʳ {a} {b} {d} e = begin
    a                ≈⟨ Sol.solve 2 (λ a d → a Sol.:= (a Sol.:+ d) Sol.:+ Sol.:- d) refl a d ⟩
    (a + d) + - d    ≈⟨ +-cong e refl ⟩
    (b + d) + - d    ≈⟨ sym (Sol.solve 2 (λ b d → b Sol.:= (b Sol.:+ d) Sol.:+ Sol.:- d) refl b d) ⟩
    b                ∎

  -- Σ_{i<n} 1 = ι n
  count : ∀ n → sumN n (λ _ → 1#) ≈ ι n
  count zero = sym ι0
  count (suc n) = trans (+-cong (count n) refl) (sym (ιsuc n))

  -- Telescoping: Σ_{i<n} g(i+1) + g 0 = Σ_{i<n} g i + g n.
  shift : ∀ n (g : ℕ → Carrier) → sumN n (λ i → g (suc i)) + g 0 ≈ sumN n g + g n
  shift zero g = trans (+-identityˡ _) (sym (+-identityˡ _))
  shift (suc n) g = begin
    (sumN n (λ i → g (suc i)) + g (suc n)) + g 0 ≈⟨ Sol.solve 3 (λ a b c → (a Sol.:+ b) Sol.:+ c Sol.:= (a Sol.:+ c) Sol.:+ b) refl _ _ _ ⟩
    (sumN n (λ i → g (suc i)) + g 0) + g (suc n) ≈⟨ +-cong (shift n g) refl ⟩
    (sumN n g + g n) + g (suc n)                 ∎

-- The power sums S_m = Σ_{i<p} (ι i)^m.
S : ℕ → Carrier
S m = sumN p (λ i → ι i ^ m)

-- The shift invariance of the nodes.
shift-invariant : ∀ m → sumN p (λ i → (ι i + 1#) ^ m) ≈ S m
shift-invariant m = cancelʳ {d = ι 0 ^ m} (begin
  sumN p (λ i → (ι i + 1#) ^ m) + ι 0 ^ m   ≈⟨ +-cong (sumN-cong p (λ i _ → ^-congˡ m (sym (ιsuc i)))) refl ⟩
  sumN p (λ i → ι (suc i) ^ m) + ι 0 ^ m    ≈⟨ shift p (λ i → ι i ^ m) ⟩
  S m + ι p ^ m                             ≈⟨ +-cong refl (^-congˡ m (trans ιp (sym ι0))) ⟩
  S m + ι 0 ^ m                             ∎)

-- (ι i + 1)^m = Σ_{k≤m} C(m,k) (ι i)^k, with the binomial coefficients read in R through ι.
expand : ∀ m x → (x + 1#) ^ m ≈ sumN (suc m) (λ k → ι (m C k) * x ^ k)
expand m x = begin
  (x + 1#) ^ m                                              ≈⟨ theorem m x 1# ⟩
  binomialExpansion x 1# m                                  ≈⟨ sum≈sumN (suc m) (λ k → (m C k) × (x ^ k * 1# ^ (m ∸ k))) ⟩
  sumN (suc m) (λ k → (m C k) × (x ^ k * 1# ^ (m ∸ k)))     ≈⟨ sumN-cong (suc m) (λ k _ → trans (×-ι (m C k) _) (*-cong refl (trans (*-cong refl (1^ (m ∸ k))) (*-identityʳ _)))) ⟩
  sumN (suc m) (λ k → ι (m C k) * x ^ k)                    ∎

-- Σ_{k≤m} C(m,k) S_k = S_m.
binomial-sums : ∀ m → sumN (suc m) (λ k → ι (m C k) * S k) ≈ S m
binomial-sums m = begin
  sumN (suc m) (λ k → ι (m C k) * S k)                         ≈⟨ sumN-cong (suc m) (λ k _ → sumN-scale p (ι (m C k)) (λ i → ι i ^ k)) ⟩
  sumN (suc m) (λ k → sumN p (λ i → ι (m C k) * ι i ^ k))      ≈⟨ sumN-swap (suc m) p (λ k i → ι (m C k) * ι i ^ k) ⟩
  sumN p (λ i → sumN (suc m) (λ k → ι (m C k) * ι i ^ k))      ≈⟨ sumN-cong p (λ i _ → sym (expand m (ι i))) ⟩
  sumN p (λ i → (ι i + 1#) ^ m)                                ≈⟨ shift-invariant m ⟩
  S m                                                          ∎

private
  n∸ : ∀ m → suc m ∸ m ≡.≡ 1
  n∸ zero = ≡.refl
  n∸ (suc m) = n∸ m

  suc-C : ∀ m → suc m C m ≡.≡ suc m
  suc-C m = ≡.trans (nCk≡nC[n∸k] (NP.n≤1+n m)) (≡.trans (≡.cong (suc m C_) (n∸ m)) (nC1≡n (suc m)))

  ι1 : ι 1 ≈ 1#
  ι1 = trans (ιsuc 0) (trans (+-cong ι0 refl) (+-identityˡ 1#))

  ι-top : ∀ m → ι (m C m) ≈ 1#
  ι-top m = trans (reflexive (≡.cong ι (nCn≡1 m))) ι1

  -- The sum below the top term: Σ_{k<m} C(m,k) S_k = 0.
  lower : ∀ m → sumN m (λ k → ι (m C k) * S k) ≈ 0#
  lower m = cancelʳ {d = S m} (begin
    sumN m (λ k → ι (m C k) * S k) + S m              ≈⟨ +-cong refl (sym (trans (*-cong (ι-top m) refl) (*-identityˡ _))) ⟩
    sumN (suc m) (λ k → ι (m C k) * S k)              ≈⟨ binomial-sums m ⟩
    S m                                                ≈⟨ sym (+-identityˡ _) ⟩
    0# + S m                                           ∎)

-- S_m = 0 for m + 1 < p. Strong induction: S_k = 0 for k < m leaves ι(m+1)·S_m = 0 in `lower (m+1)`.
private
  Z : ℕ → Set ℓ
  Z m = ∀ k → k < m → S k ≈ 0#

  step : ∀ m → suc m < p → Z m → S m ≈ 0#
  step m lt z with unit (suc m) ℕ.z<s lt
  ... | y , e = begin
    S m                  ≈⟨ sym (*-identityˡ _) ⟩
    1# * S m             ≈⟨ *-cong (sym e) refl ⟩
    (ι (suc m) * y) * S m ≈⟨ *-cong (*-comm _ _) refl ⟩
    (y * ι (suc m)) * S m ≈⟨ *-assoc _ _ _ ⟩
    y * (ι (suc m) * S m) ≈⟨ *-cong refl top ⟩
    y * 0#               ≈⟨ zeroʳ y ⟩
    0#                   ∎
    where
    zp : sumN m (λ k → ι (suc m C k) * S k) ≈ 0#
    zp = sumN-zero m _ (λ k lt' → trans (*-cong refl (z k lt')) (zeroʳ _))
    top : ι (suc m) * S m ≈ 0#
    top = begin
      ι (suc m) * S m                          ≈⟨ *-cong (sym (reflexive (≡.cong ι (suc-C m)))) refl ⟩
      ι (suc m C m) * S m                      ≈⟨ trans (sym (+-identityˡ _)) (+-cong (sym zp) refl) ⟩
      sumN (suc m) (λ k → ι (suc m C k) * S k) ≈⟨ lower (suc m) ⟩
      0#                                       ∎

  all-Z : ∀ m → m < p → Z m
  all-Z zero lt k ()
  all-Z (suc m) lt k k<sm with NP.m<1+n⇒m<n∨m≡n k<sm
  ... | inj₁ k<m = all-Z m (NP.<-trans (NP.n<1+n m) lt) k k<m
  ... | inj₂ ≡.refl = step m lt (all-Z m (NP.<-trans (NP.n<1+n m) lt))

power-sum : ∀ m → suc m < p → S m ≈ 0#
power-sum m lt = step m lt (all-Z m (NP.<-trans (NP.n<1+n m) lt))

-- Σ_{i<p} Σ_{k<n} c_k (ι i)^k = 0 for n < p.
sum-poly : ∀ n (c : ℕ → Carrier) → n < p → sumN p (λ i → sumN n (λ k → c k * ι i ^ k)) ≈ 0#
sum-poly n c lt = begin
  sumN p (λ i → sumN n (λ k → c k * ι i ^ k))   ≈⟨ sumN-swap p n (λ i k → c k * ι i ^ k) ⟩
  sumN n (λ k → sumN p (λ i → c k * ι i ^ k))   ≈⟨ sumN-cong n (λ k _ → sym (sumN-scale p (c k) (λ i → ι i ^ k))) ⟩
  sumN n (λ k → c k * S k)                      ≈⟨ sumN-zero n _ (λ k k<n → trans (*-cong refl (power-sum k (NP.≤-<-trans k<n lt))) (zeroʳ _)) ⟩
  0#                                            ∎

-- List polynomials are sums of their monomials.
eval-sumN : ∀ f x → eval f x ≈ sumN (length f) (λ k → coeff f k * x ^ k)
eval-sumN [] x = refl
eval-sumN (a ∷ f) x = begin
  a + x * eval f x                                         ≈⟨ +-cong (sym (*-identityʳ a)) (*-cong refl (eval-sumN f x)) ⟩
  a * 1# + x * sumN (length f) (λ k → coeff f k * x ^ k)   ≈⟨ +-cong refl (sumN-scale (length f) x _) ⟩
  a * 1# + sumN (length f) (λ k → x * (coeff f k * x ^ k)) ≈⟨ +-cong refl (sumN-cong (length f) (λ k _ → Sol.solve 3 (λ x c y → x Sol.:* (c Sol.:* y) Sol.:= c Sol.:* (x Sol.:* y)) refl x _ _)) ⟩
  a * 1# + sumN (length f) (λ k → coeff f k * (x * x ^ k)) ≈⟨ sym (sumN-head (length f) (λ k → coeff (a ∷ f) k * x ^ k)) ⟩
  sumN (suc (length f)) (λ k → coeff (a ∷ f) k * x ^ k)    ∎

-- Σ_{i<p} f(ι i) = 0 when f has fewer than p coefficients.
sum-eval : ∀ f → length f < p → sumN p (λ i → eval f (ι i)) ≈ 0#
sum-eval f lt = trans (sumN-cong p (λ i _ → eval-sumN f (ι i))) (sum-poly (length f) (coeff f) lt)

private
  pred-ok : ∀ n m → n < m → m ≡.≡ suc (pred m)
  pred-ok n (suc m) _ = ≡.refl

-- f(0) + Σ_{0<i<p} f(ι i) = 0 when f has fewer than p coefficients: f(0) = −Σ_{θ ∈ 𝔽_p^×} f(θ).
value-at-0 : ∀ f → length f < p → eval f (ι 0) + sumN (pred p) (λ i → eval f (ι (suc i))) ≈ 0#
value-at-0 f lt = go p (pred-ok (length f) p lt) (sum-eval f lt)
  where
  go : ∀ q → q ≡.≡ suc (pred q) → sumN q (λ i → eval f (ι i)) ≈ 0# →
       eval f (ι 0) + sumN (pred q) (λ i → eval f (ι (suc i))) ≈ 0#
  go (suc q) _ h = trans (sym (sumN-head q (λ i → eval f (ι i)))) h
