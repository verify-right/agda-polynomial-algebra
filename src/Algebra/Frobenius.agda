{-# OPTIONS --safe --without-K #-}
-- The Frobenius endomorphism x ↦ x^p in characteristic p.
--
-- `absorption`: (k + 1)·C(n + 1, k + 1) = (n + 1)·C(n, k), by induction
-- with Pascal's rule. For a prime p and 0 < k < p it gives
-- p ∣ k·C(p, k), and Euclid's lemma gives p ∣ C(p, k) (`prime-divides`).
-- In a commutative ring with p·1 = 0 every middle term of the binomial
-- expansion of (x + y)^p vanishes, so
--   (x + y)^p = x^p + y^p     (`frobenius-+`),
--   (x y)^p = x^p y^p         (`frobenius-*`),   1^p = 1, 0^p = 0:
-- x ↦ x^p is a ring endomorphism. If the coefficients of f are fixed by
-- it, then f(α^p) = f(α)^p (`frobenius-eval`), so roots go to roots
-- (`frobenius-root`): in F[X]/(f) over F = 𝔽_p, X, X^p, X^(p²), … are
-- roots of f, the conjugates of the root X. The multiples n·1 are fixed
-- (`fermat`: (n·1)^p = n·1, Fermat's little theorem in characteristic p,
-- by induction on n with (1 + x)^p = 1 + x^p).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter V, §5 (the Frobenius map in characteristic p).
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `add_pow_char` (Mathlib/Algebra/CharP/Lemmas.lean) and
--   `Nat.Prime.dvd_choose_self` (Mathlib/Data/Nat/Choose/Dvd.lean).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Primality using (Prime)
module Algebra.Frobenius {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
import Data.Nat.Properties as ℕP
open import Data.Nat.Combinatorics using (_C_; nCk+nC[k+1]≡[n+1]C[k+1]; nC1≡n; nCn≡1)
open import Data.Nat.Divisibility using (_∣_; divides; ∣⇒≤)
open import Data.Nat.Primality using (euclidsLemma; prime⇒nonZero)
open import Data.Fin.Base using (Fin; toℕ; inject₁; fromℕ)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (toℕ-inject₁; toℕ-fromℕ; toℕ<n)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-assocˡ; ×-assoc-*; ×-congˡ; ×-homo-0; ×-homo-1; ×-congʳ)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using (^-distrib-*)
import Algebra.Properties.CommutativeSemiring.Binomial commutativeSemiring as Binomial
open import Algebra.Properties.Semiring.Binomial semiring using ()
open import Algebra.Properties.Monoid.Sum +-monoid using (sum; sum-init-last; sum-cong-≋)
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Divisibility of binomial coefficients.

absorption : ∀ n k → suc k ℕ.* (suc n C suc k) ≡ suc n ℕ.* (n C k)
absorption zero zero = P.refl
absorption zero (suc k) = ℕP.*-zeroʳ (suc (suc k))
absorption (suc n) zero = P.trans (ℕP.+-identityʳ _) (P.trans (nC1≡n (suc (suc n))) (P.sym (ℕP.*-identityʳ (suc (suc n)))))
absorption (suc n) (suc j) = begin≡
  where
  a = suc n C suc j
  b = suc n C suc (suc j)
  c₀ = n C j
  c₁ = n C suc j
  ih₀ : suc j ℕ.* a ≡ suc n ℕ.* c₀
  ih₀ = absorption n j
  ih₁ : suc (suc j) ℕ.* b ≡ suc n ℕ.* c₁
  ih₁ = absorption n (suc j)
  pascal : c₀ ℕ.+ c₁ ≡ a
  pascal = nCk+nC[k+1]≡[n+1]C[k+1] n j
  step₁ : ∀ j a b → suc (suc j) ℕ.* (a ℕ.+ b) ≡ (suc j ℕ.* a ℕ.+ a) ℕ.+ suc (suc j) ℕ.* b
  step₁ = solve-∀
  step₂ : ∀ n c₀ a c₁ → (suc n ℕ.* c₀ ℕ.+ a) ℕ.+ suc n ℕ.* c₁ ≡ suc n ℕ.* (c₀ ℕ.+ c₁) ℕ.+ a
  step₂ = solve-∀
  step₃ : ∀ n a → suc n ℕ.* a ℕ.+ a ≡ suc (suc n) ℕ.* a
  step₃ = solve-∀
  begin≡ : suc (suc j) ℕ.* (suc (suc n) C suc (suc j)) ≡ suc (suc n) ℕ.* a
  begin≡ = P.trans (P.cong (suc (suc j) ℕ.*_) (P.sym (nCk+nC[k+1]≡[n+1]C[k+1] (suc n) (suc j)))) (P.trans (step₁ j a b) (P.trans (P.cong₂ (λ u v → (u ℕ.+ a) ℕ.+ v) ih₀ ih₁)
    (P.trans (step₂ n c₀ a c₁) (P.trans (P.cong (λ u → suc n ℕ.* u ℕ.+ a) pascal) (step₃ n a)))))

-- p ∣ C(p, k) for 0 < k < p.
prime-divides : ∀ {p} → Prime p → ∀ k → 0 ℕ.< k → k ℕ.< p → p ∣ (p C k)
prime-divides {suc n} pr (suc j) _ k<p with euclidsLemma (suc j) (suc n C suc j) pr
  (divides (n C j) (P.trans (absorption n j) (ℕP.*-comm (suc n) (n C j))))
... | inj₂ p∣C = p∣C
... | inj₁ p∣k = Data.Empty.⊥-elim (ℕP.<⇒≱ k<p (∣⇒≤ p∣k))
  where import Data.Empty

------------------------------------------------------------------------
-- Characteristic p.

module Characteristic {p} (prime : Prime p) (char : p × 1# ≈ 0#) where

  -- Multiples of p vanish.
  vanish : ∀ {m} → p ∣ m → ∀ x → m × x ≈ 0#
  vanish {m} (divides q P.refl) x = begin
    (q ℕ.* p) × x       ≈⟨ sym (×-assocˡ x q p) ⟩
    q × (p × x)          ≈⟨ ×-congʳ q px ⟩
    q × 0#               ≈⟨ zero× q ⟩
    0#                   ∎
    where
    px : p × x ≈ 0#
    px = begin
      p × x              ≈⟨ ×-congʳ p (sym (*-identityˡ x)) ⟩
      p × (1# * x)       ≈⟨ sym (×-assoc-* p 1# x) ⟩
      (p × 1#) * x       ≈⟨ *-congʳ char ⟩
      0# * x             ≈⟨ zeroˡ x ⟩
      0#                 ∎
    zero× : ∀ q → q × 0# ≈ 0#
    zero× zero = refl
    zero× (suc q) = trans (+-congˡ (zero× q)) (+-identityˡ 0#)

  frobenius-+ : ∀ x y → (x + y) ^ p ≈ x ^ p + y ^ p
  frobenius-+ x y = go p P.refl
    where
    open Binomial using (theorem)
    open import Algebra.Properties.Semiring.Binomial semiring using (binomialTerm; binomialExpansion)
    go : ∀ n → n ≡ p → (x + y) ^ n ≈ x ^ p + y ^ p
    go zero eq = Data.Empty.⊥-elim (ℕP.<-irrefl P.refl (P.subst (0 ℕ.<_) (P.sym eq) (ℕP.n≢0⇒n>0 (Data.Nat.Base.≢-nonZero⁻¹ p {{prime⇒nonZero prime}}))))
      where import Data.Empty; import Data.Nat.Base
    go (suc n) P.refl = begin
      (x + y) ^ suc n                                  ≈⟨ theorem (suc n) x y ⟩
      sum t                                            ≈⟨ refl ⟩
      t Fin.zero + sum (λ i → t (Fin.suc i))           ≈⟨ +-cong head (sum-init-last (λ i → t (Fin.suc i))) ⟩
      y ^ suc n + (sum (λ i → t (Fin.suc (inject₁ i))) + t (Fin.suc (fromℕ n)))
                                                       ≈⟨ +-congˡ (+-cong (trans (sum-cong-≋ middle) (sum-zero n)) last) ⟩
      y ^ suc n + (0# + x ^ suc n)                     ≈⟨ trans (+-congˡ (+-identityˡ _)) (+-comm _ _) ⟩
      x ^ suc n + y ^ suc n                            ∎
      where
      t = binomialTerm x y (suc n)
      head : t Fin.zero ≈ y ^ suc n
      head = trans (×-homo-1 _) (*-identityˡ _)
      middle : ∀ i → t (Fin.suc (inject₁ i)) ≈ 0#
      middle i = vanish (prime-divides prime (toℕ (Fin.suc (inject₁ i))) (ℕ.s≤s ℕ.z≤n)
        (P.subst (ℕ._< suc n) (P.sym (P.cong suc (toℕ-inject₁ i))) (ℕ.s≤s (toℕ<n i)))) _
      last : t (Fin.suc (fromℕ n)) ≈ x ^ suc n
      last = begin
        (suc n C toℕ (Fin.suc (fromℕ n))) × (x ^ toℕ (Fin.suc (fromℕ n)) * y ^ (suc n ℕ.∸ toℕ (Fin.suc (fromℕ n))))
          ≈⟨ reflexive (P.cong (λ k → (suc n C k) × (x ^ k * y ^ (suc n ℕ.∸ k))) (P.cong suc (toℕ-fromℕ n))) ⟩
        (suc n C suc n) × (x ^ suc n * y ^ (suc n ℕ.∸ suc n))
          ≈⟨ reflexive (P.cong (λ c → c × (x ^ suc n * y ^ (suc n ℕ.∸ suc n))) (nCn≡1 (suc n))) ⟩
        1 × (x ^ suc n * y ^ (n ℕ.∸ n))
          ≈⟨ trans (×-homo-1 _) (trans (*-congˡ (reflexive (P.cong (y ^_) (ℕP.n∸n≡0 n)))) (*-identityʳ _)) ⟩
        x ^ suc n ∎
      sum-zero : ∀ m → sum {m} (λ _ → 0#) ≈ 0#
      sum-zero zero = refl
      sum-zero (suc m) = trans (+-identityˡ _) (sum-zero m)

  frobenius-* : ∀ x y → (x * y) ^ p ≈ x ^ p * y ^ p
  frobenius-* x y = ^-distrib-* x y p

  ----------------------------------------------------------------------
  -- Frobenius and evaluation.

  open import Data.List.Base using (List; []; _∷_)

  -- Horner evaluation of a coefficient list (lowest degree first).
  horner : List Carrier → Carrier → Carrier
  horner [] x = 0#
  horner (c ∷ cs) x = c + x * horner cs x

  private
    zero^ : ∀ n → 0# ^ suc n ≈ 0#
    zero^ n = zeroˡ _

  -- If every coefficient is fixed by x ↦ x^p, then f(α^p) = f(α)^p.
  frobenius-eval : ∀ cs → All (λ c → c ^ p ≈ c) cs → ∀ α → horner cs (α ^ p) ≈ horner cs α ^ p
  frobenius-eval [] [] α = sym (p-zero)
    where
    p-zero : 0# ^ p ≈ 0#
    p-zero = go p P.refl
      where
      go : ∀ n → n ≡ p → 0# ^ n ≈ 0#
      go zero eq = Data.Empty.⊥-elim (Data.Nat.Base.≢-nonZero⁻¹ p {{prime⇒nonZero prime}} (P.sym eq))
        where import Data.Empty; import Data.Nat.Base
      go (suc n) _ = zero^ n
  frobenius-eval (c ∷ cs) (fixed ∷ fs) α = begin
    c + α ^ p * horner cs (α ^ p)          ≈⟨ +-cong (sym fixed) (*-congˡ (frobenius-eval cs fs α)) ⟩
    c ^ p + α ^ p * horner cs α ^ p        ≈⟨ +-congˡ (sym (frobenius-* α (horner cs α))) ⟩
    c ^ p + (α * horner cs α) ^ p          ≈⟨ sym (frobenius-+ c (α * horner cs α)) ⟩
    (c + α * horner cs α) ^ p              ∎

  -- Roots are mapped to roots.
  frobenius-root : ∀ cs → All (λ c → c ^ p ≈ c) cs → ∀ α → horner cs α ≈ 0# → horner cs (α ^ p) ≈ 0#
  frobenius-root cs fs α z = trans (frobenius-eval cs fs α) (trans (^-congˡ p z) (p-zero′ p P.refl))
    where
    open import Algebra.Properties.Semiring.Exp semiring using (^-congˡ)
    p-zero′ : ∀ n → n ≡ p → 0# ^ n ≈ 0#
    p-zero′ zero eq = Data.Empty.⊥-elim (Data.Nat.Base.≢-nonZero⁻¹ p {{prime⇒nonZero prime}} (P.sym eq))
      where import Data.Empty; import Data.Nat.Base
    p-zero′ (suc n) _ = zero^ n

  ----------------------------------------------------------------------
  -- Fermat's little theorem: the prime field is fixed.

  one^ : ∀ n → 1# ^ n ≈ 1#
  one^ zero = refl
  one^ (suc n) = trans (*-identityˡ _) (one^ n)

  fermat : ∀ n → (n × 1#) ^ p ≈ n × 1#
  fermat zero = p-zero p P.refl
    where
    p-zero : ∀ n → n ≡ p → 0# ^ n ≈ 0#
    p-zero zero eq = Data.Empty.⊥-elim (Data.Nat.Base.≢-nonZero⁻¹ p {{prime⇒nonZero prime}} (P.sym eq))
      where import Data.Empty; import Data.Nat.Base
    p-zero (suc n) _ = zeroˡ _
  fermat (suc n) = begin
    (1# + n × 1#) ^ p        ≈⟨ frobenius-+ 1# (n × 1#) ⟩
    1# ^ p + (n × 1#) ^ p    ≈⟨ +-cong (one^ p) (fermat n) ⟩
    1# + n × 1#              ∎
