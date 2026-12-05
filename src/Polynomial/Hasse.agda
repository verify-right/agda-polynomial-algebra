{-# OPTIONS --safe --cubical-compatible #-}
-- Hasse derivatives and the Taylor shift over a commutative semiring.
--
-- The k-th Hasse derivative D^[k] Xⁿ = C(n, k)·X^(n−k) needs no division,
-- so it works in every characteristic. On coefficient vectors (lowest
-- degree first) it is defined by the Leibniz rule for p = c + X·q:
--   D^[0] p = p,   D^[k+1](c + X·q) = X·D^[k+1] q + D^[k] q     (`hasse`).
-- `shift a p` is the coefficient vector of p(X + a), by Horner's rule.
--   * `shift-eval`: eval (shift a p) x = p(x + a);
--   * `taylor`: Σᵢ (D^[i] p)(a)·xⁱ = p(x + a) (`values 0 a p` lists the
--     (D^[i] p)(a)), Taylor's formula without factorials. Reference: Hasse, "Theorie der höheren Differentiale in
-- einem algebraischen Funktionenkörper mit vollkommenem Konstantenkörper
-- bei beliebiger Charakteristik", J. reine angew. Math. 175 (1936);
-- Goldschmidt, *Algebraic Functions and Projective Curves* (2003), §1.4.
open import Algebra.Bundles using (CommutativeSemiring)
module Polynomial.Hasse {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; _++_; zipWith; map; replicate; lookup; tabulate)
import Data.Nat.Base
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Vector semiring using (eval; eval-cong; eval-append; _≈ᵖ_; _^_)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add

_⊕_ : ∀ {n} → Vec Carrier n → Vec Carrier n → Vec Carrier n
_⊕_ = zipWith _+_

-- D^[k] p, same length as p.
hasse : ∀ {n} → ℕ → Vec Carrier n → Vec Carrier n
hasse zero p = p
hasse (suc k) [] = []
hasse (suc k) (c ∷ q) = (0# ∷ hasse (suc k) q) ⊕ (hasse k q ∷ʳ 0#)

-- p(X + a) = c + (X + a)·q(X + a).
shift : ∀ {n} → Carrier → Vec Carrier n → Vec Carrier n
shift a [] = []
shift a (c ∷ q) = (c ∷ replicate _ 0#) ⊕ ((0# ∷ s) ⊕ (map (a *_) s ∷ʳ 0#))
  where s = shift a q

------------------------------------------------------------------------
-- Evaluation.

eval-⊕ : ∀ {n} (u v : Vec Carrier n) x → eval (u ⊕ v) x ≈ eval u x + eval v x
eval-⊕ [] [] x = sym (+-identityˡ 0#)
eval-⊕ (a ∷ u) (b ∷ v) x = begin
  (a + b) + x * eval (u ⊕ v) x       ≈⟨ +-cong refl (trans (*-cong refl (eval-⊕ u v x)) (distribˡ x _ _)) ⟩
  (a + b) + (x * eval u x + x * eval v x) ≈⟨ Add.medial a b _ _ ⟩
  (a + x * eval u x) + (b + x * eval v x) ∎

eval-snoc : ∀ {n} (u : Vec Carrier n) x → eval (u ∷ʳ 0#) x ≈ eval u x
eval-snoc [] x = trans (+-cong refl (zeroʳ x)) (+-identityʳ 0#)
eval-snoc (a ∷ u) x = +-cong refl (*-cong refl (eval-snoc u x))

eval-zeros : ∀ n x → eval (replicate n 0#) x ≈ 0#
eval-zeros zero x = refl
eval-zeros (suc n) x = trans (+-cong refl (trans (*-cong refl (eval-zeros n x)) (zeroʳ x))) (+-identityʳ 0#)

eval-scale : ∀ {n} a (u : Vec Carrier n) x → eval (map (a *_) u) x ≈ a * eval u x
eval-scale a [] x = sym (zeroʳ a)
eval-scale a (b ∷ u) x = begin
  a * b + x * eval (map (a *_) u) x ≈⟨ +-cong refl (*-cong refl (eval-scale a u x)) ⟩
  a * b + x * (a * eval u x)        ≈⟨ +-cong refl (trans (sym (*-assoc x a _)) (trans (*-cong (*-comm x a) refl) (*-assoc a x _))) ⟩
  a * b + a * (x * eval u x)        ≈⟨ sym (distribˡ a b _) ⟩
  a * (b + x * eval u x) ∎

-- eval (shift a p) x = p(x + a).
shift-eval : ∀ {n} a (p : Vec Carrier n) x → eval (shift a p) x ≈ eval p (x + a)
shift-eval a [] x = refl
shift-eval {suc n} a (c ∷ q) x = begin
  eval ((c ∷ replicate n 0#) ⊕ ((0# ∷ s) ⊕ (map (a *_) s ∷ʳ 0#))) x
    ≈⟨ trans (eval-⊕ (c ∷ replicate n 0#) ((0# ∷ s) ⊕ (map (a *_) s ∷ʳ 0#)) x) (+-cong refl (eval-⊕ (0# ∷ s) (map (a *_) s ∷ʳ 0#) x)) ⟩
  eval (c ∷ replicate n 0#) x + (eval (0# ∷ s) x + eval (map (a *_) s ∷ʳ 0#) x)
    ≈⟨ +-cong (trans (+-cong refl (trans (*-cong refl (eval-zeros n x)) (zeroʳ x))) (+-identityʳ c))
              (+-cong (+-identityˡ _) (trans (eval-snoc (map (a *_) s) x) (eval-scale a s x))) ⟩
  c + (x * eval s x + a * eval s x)
    ≈⟨ +-cong refl (sym (distribʳ (eval s x) x a)) ⟩
  c + (x + a) * eval s x
    ≈⟨ +-cong refl (*-cong refl (shift-eval a q x)) ⟩
  c + (x + a) * eval q (x + a) ∎
  where s = shift a q

------------------------------------------------------------------------
-- The coefficients of p(X + a) are Hasse derivatives at a.

-- eval of D^[k+1](c ∷ q) at a.
hasse-eval : ∀ {n} k c (q : Vec Carrier n) a →
  eval (hasse (suc k) (c ∷ q)) a ≈ a * eval (hasse (suc k) q) a + eval (hasse k q) a
hasse-eval k c q a = trans (eval-⊕ (0# ∷ hasse (suc k) q) (hasse k q ∷ʳ 0#) a)
  (+-cong (+-identityˡ _) (eval-snoc (hasse k q) a))

import Relation.Binary.PropositionalEquality as Eq

-- D^[k] q vanishes for k ≥ length q.
hasse-vanish : ∀ {m} (q : Vec Carrier m) k → m Data.Nat.Base.≤ k → ∀ a → eval (hasse k q) a ≈ 0#
hasse-vanish [] zero _ a = refl
hasse-vanish [] (suc k) _ a = refl
hasse-vanish (c ∷ q) (suc k) (Data.Nat.Base.s≤s m≤k) a = begin
  eval (hasse (suc k) (c ∷ q)) a                  ≈⟨ hasse-eval k c q a ⟩
  a * eval (hasse (suc k) q) a + eval (hasse k q) a ≈⟨ +-cong (*-cong refl (hasse-vanish q (suc k) (NP.m≤n⇒m≤1+n m≤k) a)) (hasse-vanish q k m≤k a) ⟩
  a * 0# + 0#                                       ≈⟨ trans (+-identityʳ _) (zeroʳ a) ⟩
  0# ∎
  where import Data.Nat.Properties as NP

-- The Hasse values (D^[i] p)(a), i < length p, and their shifts.
values : ∀ {m} → ℕ → Carrier → Vec Carrier m → Vec Carrier m
values k a q = tabulate (λ i → eval (hasse (k Data.Nat.Base.+ toℕ i) q) a)

-- Σᵢ (a·fᵢ + gᵢ)xⁱ = a·Σᵢ fᵢxⁱ + Σᵢ gᵢxⁱ.
tabulate-affine : ∀ {n} a (f g : Fin n → Carrier) x →
  eval (tabulate (λ i → a * f i + g i)) x ≈ a * eval (tabulate f) x + eval (tabulate g) x
tabulate-affine {zero} a f g x = sym (trans (+-cong (zeroʳ a) refl) (+-identityʳ 0#))
tabulate-affine {suc n} a f g x = begin
  (a * f F.zero + g F.zero) + x * eval (tabulate (λ i → a * f (F.suc i) + g (F.suc i))) x
    ≈⟨ +-cong refl (*-cong refl (tabulate-affine a (λ i → f (F.suc i)) (λ i → g (F.suc i)) x)) ⟩
  (a * f F.zero + g F.zero) + x * (a * F′ + G′)
    ≈⟨ solve 6 (λ a f₀ g₀ x F G → (a :* f₀ :+ g₀) :+ x :* (a :* F :+ G) := a :* (f₀ :+ x :* F) :+ (g₀ :+ x :* G)) refl a (f F.zero) (g F.zero) x F′ G′ ⟩
  a * (f F.zero + x * F′) + (g F.zero + x * G′) ∎
  where
  open import Algebra.Solver.Ring.NaturalCoefficients.Default R using (solve; _:+_; _:*_; _:=_)
  F′ = eval (tabulate (λ i → f (F.suc i))) x
  G′ = eval (tabulate (λ i → g (F.suc i))) x

private
  -- A last coefficient that vanishes can be dropped.
  drop-last : ∀ n (g : Fin (suc n) → Carrier) x → g (F.fromℕ n) ≈ 0# →
    eval (tabulate g) x ≈ eval (tabulate (λ i → g (F.inject₁ i))) x
  drop-last zero g x g0 = trans (+-cong g0 (zeroʳ x)) (+-identityʳ 0#)
  drop-last (suc n) g x gl = +-cong refl (*-cong refl (drop-last n (λ i → g (F.suc i)) x gl))

  tabulate-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → ∀ x → eval (tabulate f) x ≈ eval (tabulate g) x
  tabulate-cong {zero} h x = refl
  tabulate-cong {suc n} h x = +-cong (h F.zero) (*-cong refl (tabulate-cong (λ i → h (F.suc i)) x))

  inject-toℕ : ∀ {n} (i : Fin n) → toℕ (F.inject₁ i) Eq.≡ toℕ i
  inject-toℕ F.zero = Eq.refl
  inject-toℕ (F.suc i) = Eq.cong suc (inject-toℕ i)

  hasse-index : ∀ {m} (q : Vec Carrier m) {j k} → j Eq.≡ k → ∀ a → eval (hasse j q) a ≈ eval (hasse k q) a
  hasse-index q Eq.refl a = refl

  toℕ-fromℕ : ∀ n → toℕ (F.fromℕ n) Eq.≡ n
  toℕ-fromℕ zero = Eq.refl
  toℕ-fromℕ (suc n) = Eq.cong suc (toℕ-fromℕ n)

-- (values 0 a q)(x) = q(a) + x·(values 1 a q)(x).
values-step : ∀ {m} a (q : Vec Carrier m) x → eval (values 0 a q) x ≈ eval q a + x * eval (values 1 a q) x
values-step a [] x = sym (trans (+-cong refl (zeroʳ x)) (+-identityʳ 0#))
values-step {suc m} a q x = +-cong refl (*-cong refl (sym chain))
  where
  import Data.Nat.Properties as NP
  chain : eval (values 1 a q) x ≈ eval (tabulate {n = m} (λ i → eval (hasse (suc (toℕ i)) q) a)) x
  chain = begin
    eval (values 1 a q) x
      ≈⟨ drop-last m (λ i → eval (hasse (suc (toℕ i)) q) a) x
           (trans (hasse-index q (Eq.cong suc (toℕ-fromℕ m)) a) (hasse-vanish q (suc m) NP.≤-refl a)) ⟩
    eval (tabulate {n = m} (λ i → eval (hasse (suc (toℕ (F.inject₁ i))) q) a)) x
      ≈⟨ tabulate-cong {n = m} {f = λ i → eval (hasse (suc (toℕ (F.inject₁ {m} i))) q) a} {g = λ i → eval (hasse (suc (toℕ i)) q) a} (λ i → hasse-index q (Eq.cong suc (inject-toℕ i)) a) x ⟩
    eval (tabulate {n = m} (λ i → eval (hasse (suc (toℕ i)) q) a)) x ∎

-- Taylor's formula: Σᵢ (D^[i] p)(a)·xⁱ = p(x + a).
taylor : ∀ {n} a (p : Vec Carrier n) x → eval (values 0 a p) x ≈ eval p (x + a)
taylor a [] x = refl
taylor {suc n} a (c ∷ q) x = begin
  eval (c ∷ q) a + x * eval (tabulate {n = n} (λ i → eval (hasse (suc (toℕ i)) (c ∷ q)) a)) x
    ≈⟨ +-cong refl (*-cong refl (tabulate-cong {n = n} {f = λ i → eval (hasse (suc (toℕ i)) (c ∷ q)) a} {g = λ i → a * eval (hasse (suc (toℕ i)) q) a + eval (hasse (toℕ i) q) a} (λ i → hasse-eval (toℕ i) c q a) x)) ⟩
  eval (c ∷ q) a + x * eval (tabulate {n = n} (λ i → a * eval (hasse (suc (toℕ i)) q) a + eval (hasse (toℕ i) q) a)) x
    ≈⟨ +-cong refl (*-cong refl (tabulate-affine {n} a (λ i → eval (hasse (suc (toℕ i)) q) a) (λ i → eval (hasse (toℕ i) q) a) x)) ⟩
  (c + a * eval q a) + x * (a * eval T₁ x + eval T₀ x)
    ≈⟨ arrange ⟩
  c + (x + a) * eval T₀ x
    ≈⟨ +-cong refl (*-cong refl (taylor a q x)) ⟩
  c + (x + a) * eval q (x + a) ∎
  where
  T₀ = values 0 a q
  T₁ = values 1 a q
  arrange : (c + a * eval q a) + x * (a * eval T₁ x + eval T₀ x) ≈ c + (x + a) * eval T₀ x
  arrange = begin
    (c + a * eval q a) + x * (a * eval T₁ x + eval T₀ x)
      ≈⟨ solve 6 (λ c a Q x A Z → (c :+ a :* Q) :+ x :* (a :* A :+ Z) := c :+ (x :* Z :+ a :* (Q :+ x :* A))) refl c a (eval q a) x (eval T₁ x) (eval T₀ x) ⟩
    c + (x * eval T₀ x + a * (eval q a + x * eval T₁ x))
      ≈⟨ +-cong refl (+-cong refl (*-cong refl (sym (values-step a q x)))) ⟩
    c + (x * eval T₀ x + a * eval T₀ x)
      ≈⟨ +-cong refl (sym (distribʳ (eval T₀ x) x a)) ⟩
    c + (x + a) * eval T₀ x ∎
    where open import Algebra.Solver.Ring.NaturalCoefficients.Default R using (solve; _:+_; _:*_; _:=_)


------------------------------------------------------------------------
-- Multiplicity from vanishing Hasse derivatives.

-- If (D^[i] p)(a) = 0 for i < t, then p(x + a) = xᵗ·r(x), where r lists
-- the remaining Hasse values: a is a zero of p of multiplicity ≥ t
-- (2026/448, Definition 2.1, with mult read through Taylor's formula).
vanishing : ∀ {t m} a (p : Vec Carrier (t Data.Nat.Base.+ m)) (r : Vec Carrier m) →
  values 0 a p ≈ᵖ replicate t 0# ++ r → ∀ x → eval p (x + a) ≈ (x ^ t) * eval r x
vanishing {t} a p r h x = begin
  eval p (x + a)                          ≈⟨ sym (taylor a p x) ⟩
  eval (values 0 a p) x                   ≈⟨ eval-cong (values 0 a p) (replicate t 0# ++ r) h x ⟩
  eval (replicate t 0# ++ r) x            ≈⟨ eval-append (replicate t 0#) r x ⟩
  eval (replicate t 0#) x + (x ^ t) * eval r x ≈⟨ trans (+-cong (eval-zeros t x) refl) (+-identityˡ _) ⟩
  (x ^ t) * eval r x ∎
