{-# OPTIONS --safe --without-K #-}

-- Multiplicities of a monic irreducible factor in a product of monic irreducible factors.
--
-- For a monic irreducible P and a list L of monic irreducible factors, let cnt L be the number of
-- entries of L that are associated to P. Then P^j divides the product of L exactly when j ≤ cnt L.
-- The proof is an induction on L. It uses only the prime property of P (`euclid-lemma`) and
-- cancellation in the integral domain of polynomials. No permutation of L is needed.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)

module Algebra.Polynomial.MonicPower {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {q : ℕ} (to : A → Fin q) (from : Fin q → A)
  (from-to : ∀ a → from (to a) ≡ a)
  where

open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isField _≟_ as Deg
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
open import Algebra.Polynomial.MonicCount isField _≟_ inverse
open import Algebra.Polynomial.MonicFactor isField _≟_ inverse nontrivial
open Search to from from-to

-- Powers of a polynomial.
pow : Poly → ℕ → Poly
pow P zero = const 1#
pow P (suc j) = P *ₚ pow P j

-- Truth values of decisions.
decBool : ∀ {Q : Set} → Dec Q → Bool
decBool (yes _) = true
decBool (no _) = false

decBool-true : ∀ {Q : Set} (d : Dec Q) → decBool d ≡ true → Q
decBool-true (yes q) _ = q
decBool-true (no _) ()

decBool-false : ∀ {Q : Set} (d : Dec Q) → decBool d ≡ false → Q → ⊥
decBool-false (yes _) ()
decBool-false (no ¬q) _ q = ¬q q

-- A decided count: step b n adds one when b is true.
step : Bool → ℕ → ℕ
step true n = suc n
step false n = n

-- cnt dec L is the number of entries of L divisible by P.
cnt : ∀ {P} → (dec : (x : MonicIrr) → Dec (P ∣ poly-of x)) → List MonicIrr → ℕ
cnt dec [] = zero
cnt dec (x ∷ xs) = step (decBool (dec x)) (cnt dec xs)

cnt-true : ∀ {P} {dec : (x : MonicIrr) → Dec (P ∣ poly-of x)} {x L} →
  decBool (dec x) ≡ true → suc (cnt dec L) ≡ cnt dec (x ∷ L)
cnt-true {dec = dec} {x} {L} e = sym (cong (λ b → step b (cnt dec L)) e)

cnt-false : ∀ {P} {dec : (x : MonicIrr) → Dec (P ∣ poly-of x)} {x L} →
  decBool (dec x) ≡ false → cnt dec (x ∷ L) ≡ cnt dec L
cnt-false {dec = dec} {x} {L} e = cong (λ b → step b (cnt dec L)) e

------------------------------------------------------------------------
-- Divisibility rules. In `a ∣ b`, b ≈ quotient *ₚ a.

∣-resp : ∀ {a b b′} → b ≈ₚ b′ → a ∣ b → a ∣ b′
∣-resp e (divides h eq) = divides h (≈-trans (≈-sym e) eq)

∣-trans : ∀ {a b c} → a ∣ b → b ∣ c → a ∣ c
∣-trans (divides h1 e1) (divides h2 e2) = divides (h2 *ₚ h1)
  (≈-trans e2 (≈-trans (*-congʳ h2 e1) (≈-sym (*-assoc h2 h1 _))))

∣-mul : ∀ {a b} c → a ∣ b → a ∣ c *ₚ b
∣-mul {a} c (divides h eq) = divides (c *ₚ h) (≈-trans (*-congʳ c eq) (≈-sym (*-assoc c h a)))

-- c·a divides c·b.
∣-scale : ∀ {a b} c → a ∣ b → (c *ₚ a) ∣ (c *ₚ b)
∣-scale {a} {b} c (divides h eq) = divides h (≈-trans (*-congʳ c eq)
  (≈-trans (≈-sym (*-assoc c h a)) (≈-trans (*-congˡ a (*-comm c h)) (*-assoc h c a))))

one-∣ : ∀ p → const 1# ∣ p
one-∣ p = divides p (≈-sym (*-identityʳ p))

-- Cancelling a nonzero factor from a divisibility.
module _ where
  cancelP : ∀ P {a b} → ¬ Zero P → (P *ₚ a) ∣ (P *ₚ b) → a ∣ b
  cancelP P {a} {b} nz (divides h eq) = divides h
    (Deg.Domain.cancel MF.integral P nz (≈-trans eq
      (≈-trans (≈-sym (*-assoc h P a)) (≈-trans (*-congˡ a (*-comm h P)) (*-assoc P h a)))))

-- An irreducible factor P of a product divides one of the factors.
module Multiplicity {P : Poly} {k : ℕ} (I : MF.Irreducible P k) (M : MonicOf P (suc k))
  (dec : (x : MonicIrr) → Dec (P ∣ poly-of x)) where

  nz : ¬ Zero P
  nz = degree-nonzero (MF.Irreducible.f-degree I)

  -- P divides P^(j+1).
  pow-P : ∀ j → P ∣ pow P (suc j)
  pow-P j = divides (pow P j) (*-comm P (pow P j))

  -- x·R ≈ P·(x·g) when R ≈ g·P.
  e : ∀ x g {R} → R ≈ₚ g *ₚ P → x *ₚ R ≈ₚ P *ₚ (x *ₚ g)
  e x g eR = ≈-trans (*-congʳ x eR) (≈-trans (≈-sym (*-assoc x g P)) (*-comm (x *ₚ g) P))

  -- If P does not divide x, then P^j divides x·R only if P^j divides R.
  coprime-pow : ∀ (x R : Poly) → ¬ (P ∣ x) → ∀ j → pow P j ∣ (x *ₚ R) → pow P j ∣ R
  coprime-pow x R nd zero _ = one-∣ R
  coprime-pow x R nd (suc j) h with MF.euclid-lemma x R I (∣-trans (pow-P j) h)
  ... | inj₁ dx = ⊥-elim (nd dx)
  ... | inj₂ (divides g eR) = ∣-resp (≈-trans (*-comm P g) (≈-sym eR)) (∣-scale P
      (coprime-pow x g nd j (cancelP P nz (∣-resp (e x g eR) h))))

  unsuc : ∀ {j n} → suc j ≤ suc n → j ≤ n
  unsuc (s≤s p) = p

  -- The factor x of the list, and its association with P when P divides x.
  assoc-of : ∀ x → P ∣ poly-of x → poly-of x ≈ₚ P
  assoc-of x d = assoc-MI I M x d

  mutual
    fwd-cons : ∀ x L j (b : Bool) → decBool (dec x) ≡ b → pow P (suc j) ∣ prodL (x ∷ L) → suc j ≤ cnt dec (x ∷ L)
    fwd-cons x L j true eq h = subst (λ m → suc j ≤ m) (cnt-true {dec = dec} {x = x} {L = L} eq)
      (s≤s (fwd L j (cancelP P nz (∣-resp (*-congˡ (prodL L) (assoc-of x (decBool-true (dec x) eq))) h))))
    fwd-cons x L j false eq h = subst (λ m → suc j ≤ m) (sym (cnt-false {dec = dec} {x = x} {L = L} eq))
      (fwd L (suc j) (coprime-pow (poly-of x) (prodL L) (decBool-false (dec x) eq) (suc j) h))

    fwd : ∀ L j → pow P j ∣ prodL L → j ≤ cnt dec L
    fwd [] zero _ = z≤n
    fwd [] (suc j) h = ⊥-elim (not-divides-one I (∣-trans (pow-P j) h))
    fwd (x ∷ L) zero _ = z≤n
    fwd (x ∷ L) (suc j) h = fwd-cons x L j (decBool (dec x)) refl h

    bwd-cons : ∀ x L j (b : Bool) → decBool (dec x) ≡ b → suc j ≤ cnt dec (x ∷ L) → pow P (suc j) ∣ prodL (x ∷ L)
    bwd-cons x L j true eq hyp = ∣-resp (*-congˡ (prodL L) (≈-sym (assoc-of x (decBool-true (dec x) eq))))
      (∣-scale P (bwd L j (unsuc (subst (λ m → suc j ≤ m) (sym (cnt-true {dec = dec} {x = x} {L = L} eq)) hyp))))
    bwd-cons x L j false eq hyp = ∣-mul (poly-of x)
      (bwd L (suc j) (subst (λ m → suc j ≤ m) (cnt-false {dec = dec} {x = x} {L = L} eq) hyp))

    bwd : ∀ L j → j ≤ cnt dec L → pow P j ∣ prodL L
    bwd [] zero _ = one-∣ (const 1#)
    bwd [] (suc j) ()
    bwd (x ∷ L) zero _ = one-∣ (prodL (x ∷ L))
    bwd (x ∷ L) (suc j) hyp = bwd-cons x L j (decBool (dec x)) refl hyp

  -- Main statement: P^j divides the product of L exactly when j ≤ cnt L.
  pow-divides : ∀ L j → (pow P j ∣ prodL L → j ≤ cnt dec L) × (j ≤ cnt dec L → pow P j ∣ prodL L)
  pow-divides L j = fwd L j , bwd L j
