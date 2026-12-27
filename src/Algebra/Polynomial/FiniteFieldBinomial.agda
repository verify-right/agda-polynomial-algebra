{-# OPTIONS --safe --without-K #-}
-- C(q, i)·1 = 0 for 0 < i < q in a field with q elements.
--
-- Let q = m + 1 and let a₁, …, a_q be distinct elements of an integral
-- domain A with a^q = a for all a. The polynomial
--   G = Σ_{0<i<q} (C(q, i)·1) X^i
-- has q coefficients. By the binomial theorem and a^q = a,
--   G(a) = (a + 1)^q − a^q − 1 = (a + 1) − a − 1 = 0
-- at each a_j. A polynomial with q coefficients and q distinct roots is
-- zero (`Algebra.Polynomial.Roots.Domain.zero-of-roots`), so every
-- C(q, i)·1 vanishes. The result is the hypothesis of
-- `Algebra.BinomialVanishing` and `Algebra.Polynomial.HasseFrobenius`.
-- For A = Fin q, the list of all elements and a^q = a come from
-- `LinearAlgebra.FiniteFieldFrobenius.frobenius` (agda-linear-algebra).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter V, §5
--   (the polynomial X^q − X has all q elements of the field as roots).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.List.Base using (List; length; foldr; replicate)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Nat.Base using (ℕ; suc)
module Algebra.Polynomial.FiniteFieldBinomial {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (1≢0 : 𝟙 ≢ 𝟘) (integral : ∀ {a b} → a ≢ 𝟘 → b ≢ 𝟘 → (a ⊗ b) ≢ 𝟘)
  {m : ℕ} (roots : List A) (length-roots : length roots ≡ suc m)
  (distinct : AllPairs _≢_ roots)
  (fermat : ∀ a → foldr _⊗_ 𝟙 (replicate (suc m) a) ≡ a)
  where

open import Algebra.Polynomial.Base isRing using (Ring; _≈ₚ_; coeff; at; eval)
open import Algebra.Polynomial.Roots isRing _≟_ as Roots using ()
open import Algebra.Polynomial.Degree isRing _≟_ using (Zero)
import Algebra.BinomialVanishing as BV
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (_≈_; -_; _+_; _*_; 0#; 1#; setoid; refl; sym; trans; +-cong; +-congˡ; *-congˡ; *-congʳ;
  +-identityˡ; *-identityˡ; *-identityʳ; zeroˡ; reflexive; semiring; commutativeSemiring; +-monoid)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-assoc-*; ×-congʳ; ×-homo-1)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum; sum-init-last; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
import Algebra.Properties.CommutativeSemiring.Binomial commutativeSemiring as Binomial
open import Algebra.Properties.Semiring.Binomial semiring using (binomialTerm)
open import Polynomial.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Combinatorics using (_C_; nCn≡1)
open import Data.Fin.Base using (Fin; toℕ; inject₁; fromℕ)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (toℕ-inject₁; toℕ-fromℕ)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality as P using (cong)
open import Relation.Binary.Reasoning.Setoid setoid

private
  q = suc m

  -- the list h 0, …, h (n−1)
  mk : (ℕ → A) → ℕ → List A
  mk h zero = []
  mk h (suc n) = h 0 ∷ mk (λ i → h (suc i)) n

  length-mk : ∀ h n → length (mk h n) ≡ n
  length-mk h zero = P.refl
  length-mk h (suc n) = cong suc (length-mk (λ i → h (suc i)) n)

  coeff-mk : ∀ h n i → i < n → coeff (mk h n) i ≡ h i
  coeff-mk h (suc n) zero _ = P.refl
  coeff-mk h (suc n) (suc i) (s≤s i<n) = coeff-mk (λ j → h (suc j)) n i i<n

  eval-mk : ∀ h n a → eval (mk h n) a ≡ sum {n} (λ i → h (toℕ i) * a ^ toℕ i)
  eval-mk h zero a = P.refl
  eval-mk h (suc n) a = begin
    h 0 + a * eval (mk (λ i → h (suc i)) n) a
      ≈⟨ +-congˡ (*-congˡ (eval-mk (λ i → h (suc i)) n a)) ⟩
    h 0 + a * sum {n} (λ i → h (suc (toℕ i)) * a ^ toℕ i)
      ≈⟨ +-congˡ (*-distribˡ-sum {n} a (λ i → h (suc (toℕ i)) * a ^ toℕ i)) ⟩
    h 0 + sum {n} (λ i → a * (h (suc (toℕ i)) * a ^ toℕ i))
      ≈⟨ +-cong (sym (*-identityʳ (h 0))) (sum-cong-≋ {n} (λ i →
           solve 3 (λ a h p → a :* (h :* p) := h :* (a :* p)) P.refl a (h (suc (toℕ i))) (a ^ toℕ i))) ⟩
    h 0 * 1# + sum {n} (λ i → h (suc (toℕ i)) * (a * a ^ toℕ i)) ∎

  one-pow : ∀ k → 1# ^ k ≈ 1#
  one-pow zero = refl
  one-pow (suc k) = trans (*-congʳ refl) (trans (*-identityˡ _) (one-pow k))

  -- coefficients of G: 0, C(q,1)·1, …, C(q,m)·1
  g : ℕ → A
  g zero = 0#
  g (suc i) = (q C suc i) × 1#

  G : List A
  G = mk g q

  -- (a + 1)^q split into first, middle and last binomial terms
  expand : ∀ a → (a + 1#) ^ q ≈ 1# + (sum {m} (λ i → g (suc (toℕ i)) * a ^ suc (toℕ i)) + a ^ q)
  expand a = begin
    (a + 1#) ^ q                        ≈⟨ Binomial.theorem q a 1# ⟩
    sum t                               ≈⟨ refl ⟩
    t Fin.zero + sum (λ i → t (Fin.suc i))
      ≈⟨ +-cong head (sum-init-last (λ i → t (Fin.suc i))) ⟩
    1# + (sum (λ i → t (Fin.suc (inject₁ i))) + t (Fin.suc (fromℕ m)))
      ≈⟨ +-congˡ (+-cong (sum-cong-≋ {m} middle) last) ⟩
    1# + (sum {m} (λ i → g (suc (toℕ i)) * a ^ suc (toℕ i)) + a ^ q) ∎
    where
    t = binomialTerm a 1# q
    head : t Fin.zero ≈ 1#
    head = trans (×-homo-1 _) (trans (*-identityˡ _) (one-pow q))
    middle : ∀ i → t (Fin.suc (inject₁ i)) ≈ g (suc (toℕ i)) * a ^ suc (toℕ i)
    middle i = trans (reflexive (cong (λ k → (q C k) × (a ^ k * 1# ^ (q ℕ.∸ k))) (cong suc (toℕ-inject₁ i))))
      (trans (×-congʳ (q C suc (toℕ i)) {a ^ suc (toℕ i) * 1# ^ (q ℕ.∸ suc (toℕ i))} {a ^ suc (toℕ i)}
                (trans (*-congˡ {a ^ suc (toℕ i)} (one-pow (q ℕ.∸ suc (toℕ i)))) (*-identityʳ _)))
        (trans (×-congʳ (q C suc (toℕ i)) {a ^ suc (toℕ i)} {1# * a ^ suc (toℕ i)} (sym (*-identityˡ _)))
          (sym (×-assoc-* (q C suc (toℕ i)) 1# (a ^ suc (toℕ i))))))
    last : t (Fin.suc (fromℕ m)) ≈ a ^ q
    last = begin
      (q C toℕ (Fin.suc (fromℕ m))) × (a ^ toℕ (Fin.suc (fromℕ m)) * 1# ^ (q ℕ.∸ toℕ (Fin.suc (fromℕ m))))
        ≈⟨ reflexive (cong (λ k → (q C k) × (a ^ k * 1# ^ (q ℕ.∸ k))) (cong suc (toℕ-fromℕ m))) ⟩
      (q C q) × (a ^ q * 1# ^ (q ℕ.∸ q))
        ≈⟨ reflexive (cong (λ c → c × (a ^ q * 1# ^ (q ℕ.∸ q))) (nCn≡1 q)) ⟩
      1 × (a ^ q * 1# ^ (q ℕ.∸ q))
        ≈⟨ trans (×-homo-1 _) (trans (*-congˡ (reflexive (cong (1# ^_) (ℕP.n∸n≡0 q)))) (*-identityʳ _)) ⟩
      a ^ q ∎

  fermat′ : ∀ a → a ^ q ≈ a
  fermat′ a = P.trans (pow-foldr q a) (fermat a)
    where
    pow-foldr : ∀ n a → a ^ n ≡ foldr _⊗_ 𝟙 (replicate n a)
    pow-foldr zero a = P.refl
    pow-foldr (suc n) a = cong (a ⊗_) (pow-foldr n a)

  -- G vanishes at every a
  eval-G : ∀ a → eval G a ≡ 0#
  eval-G a = trans (eval-mk g q a) (trans head-zero mid-zero)
    where
    S = sum {m} (λ i → g (suc (toℕ i)) * a ^ suc (toℕ i))
    head-zero : sum {q} (λ i → g (toℕ i) * a ^ toℕ i) ≈ S
    head-zero = trans (+-cong (zeroˡ 1#) refl) (+-identityˡ S)
    mid-zero : S ≈ 0#
    mid-zero = trans (solve 2 (λ S a → S := (con (+ 1) :+ (S :+ a)) :+ (:- a :+ :- con (+ 1))) P.refl S a)
      (trans (cong (λ v → v + (- a + - 1#)) (trans (sym (trans (expand a) (cong (λ v → 1# + (S + v)) (fermat′ a))))
                (trans (cong (_^ q) (CommutativeRing.+-comm Ring a 1#)) (fermat′ (1# + a)))))
        (solve 1 (λ a → (con (+ 1) :+ a) :+ (:- a :+ :- con (+ 1)) := con (+ 0)) P.refl a))

open Roots.Domain 1≢0 integral using (zero-of-roots)
open import Data.List.Relation.Unary.All using (universal)

-- C(q, i)·1 = 0 for 0 < i < q.
binomial-vanishing-roots : BV.Vanishing Ring q
binomial-vanishing-roots zero () _
binomial-vanishing-roots (suc k) _ k<q =
  trans (sym (reflexive (coeff-mk g q (suc k) k<q))) (at Z (suc k))
  where
  Z : G ≈ₚ []
  Z = zero-of-roots G roots (ℕP.≤-reflexive (P.trans (length-mk g q) (P.sym length-roots)))
        distinct (universal eval-G roots)
