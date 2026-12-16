{-# OPTIONS --safe --without-K #-}
-- Coefficient ↔ evaluation transforms for multilinear polynomials over a commutative ring R.
--
-- A multilinear polynomial in n variables is a table c : {0,1}^n → R of monomial coefficients: c_S is the
-- coefficient of Π_{i∈S} r_i (S = the set of true entries), with value `monoEval c r = Σ_S c_S Π_{i∈S} r_i`.
-- Its evaluation table on the Boolean cube is the zeta transform (v_b = Σ_{S⊆b} c_S).
-- Both transforms are built from the one-variable maps  (a,b) ↦ (a, a+b)  (`zeta`)  and  (u,v) ↦ (u, v−u)  (`mobius`),
-- applied to the two halves of the table, recursively on the first variable.
--   * `mobius∘zeta`, `zeta∘mobius` : the two round trips;
--   * `zeta-+`, `zeta-scale`, `mobius-+`, `mobius-scale` : R-linearity;
--   * `mle-zeta` : the multilinear extension (`Polynomial.Multilinear.mle`) of the zeta transform of c is `monoEval c`;
--   * `zeta-restrict-false/true`, `mobius-restrict-false/true`, `monoEval-restrict-0/1`: restricting the first variable
--     (to 0, resp. 1) is definitional on the transforms: the transform of the low half, resp. low half plus high half.
-- The same one-variable maps over Fin d instead of Bool give the mixed-radix variants (not formalised here).
-- Reference: R. O'Donnell, Analysis of Boolean Functions, §1.4 (Möbius inversion on the cube);
-- Thaler, Proofs, Arguments, and Zero-Knowledge, §3.5.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MultilinearTransform {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Polynomial.Multilinear R using (Table; mle; mle-cong; mle-+; mle-scale)
open import Relation.Binary.Reasoning.Setoid setoid
open import Data.Integer.Base using (+_)
open import Polynomial.IntegerSolver R using (solve; _:+_; _:*_; _:=_; :-_; con)
import Algebra.Properties.Ring ring as RingP

-- Two halves of a table on the first variable.
lo hi : ∀ {n} → Table (suc n) → Table n
lo w b = w (false ∷ b)
hi w b = w (true ∷ b)

-- Pointwise equality of tables.
_≐_ : ∀ {n} → Table n → Table n → Set ℓ
_≐_ {n} f g = ∀ b → f b ≈ g b

infix 4 _≐_

zeta mobius : ∀ {n} → Table n → Table n
zeta {zero} w = w
zeta {suc n} w (false ∷ b) = zeta (lo w) b
zeta {suc n} w (true ∷ b) = zeta (lo w) b + zeta (hi w) b
mobius {zero} w = w
mobius {suc n} w (false ∷ b) = mobius (lo w) b
mobius {suc n} w (true ∷ b) = mobius (hi w) b - mobius (lo w) b

-- Congruence.
zeta-cong : ∀ {n} {f g : Table n} → f ≐ g → zeta f ≐ zeta g
zeta-cong {zero} e [] = e []
zeta-cong {suc n} e (false ∷ b) = zeta-cong (λ x → e (false ∷ x)) b
zeta-cong {suc n} e (true ∷ b) = +-cong (zeta-cong (λ x → e (false ∷ x)) b) (zeta-cong (λ x → e (true ∷ x)) b)

mobius-cong : ∀ {n} {f g : Table n} → f ≐ g → mobius f ≐ mobius g
mobius-cong {zero} e [] = e []
mobius-cong {suc n} e (false ∷ b) = mobius-cong (λ x → e (false ∷ x)) b
mobius-cong {suc n} e (true ∷ b) = +-cong (mobius-cong (λ x → e (true ∷ x)) b) (-‿cong (mobius-cong (λ x → e (false ∷ x)) b))

-- Linearity.
zeta-+ : ∀ {n} (f g : Table n) → zeta (λ b → f b + g b) ≐ (λ b → zeta f b + zeta g b)
zeta-+ {zero} f g [] = refl
zeta-+ {suc n} f g (false ∷ b) = zeta-+ (lo f) (lo g) b
zeta-+ {suc n} f g (true ∷ b) = trans (+-cong (zeta-+ (lo f) (lo g) b) (zeta-+ (hi f) (hi g) b))
  (solve 4 (λ a c d e → (a :+ c) :+ (d :+ e) := (a :+ d) :+ (c :+ e)) refl (zeta (lo f) b) (zeta (lo g) b) (zeta (hi f) b) (zeta (hi g) b))

mobius-+ : ∀ {n} (f g : Table n) → mobius (λ b → f b + g b) ≐ (λ b → mobius f b + mobius g b)
mobius-+ {zero} f g [] = refl
mobius-+ {suc n} f g (false ∷ b) = mobius-+ (lo f) (lo g) b
mobius-+ {suc n} f g (true ∷ b) = begin
  mobius (λ x → hi f x + hi g x) b - mobius (λ x → lo f x + lo g x) b
    ≈⟨ +-cong (mobius-+ (hi f) (hi g) b) (-‿cong (mobius-+ (lo f) (lo g) b)) ⟩
  (mobius (hi f) b + mobius (hi g) b) - (mobius (lo f) b + mobius (lo g) b)
    ≈⟨ solve 4 (λ a c d e → (a :+ c) :+ :- (d :+ e) := (a :+ :- d) :+ (c :+ :- e)) refl (mobius (hi f) b) (mobius (hi g) b) (mobius (lo f) b) (mobius (lo g) b) ⟩
  (mobius (hi f) b - mobius (lo f) b) + (mobius (hi g) b - mobius (lo g) b) ∎

zeta-scale : ∀ {n} a (f : Table n) → zeta (λ b → a * f b) ≐ (λ b → a * zeta f b)
zeta-scale {zero} a f [] = refl
zeta-scale {suc n} a f (false ∷ b) = zeta-scale a (lo f) b
zeta-scale {suc n} a f (true ∷ b) = trans (+-cong (zeta-scale a (lo f) b) (zeta-scale a (hi f) b))
  (sym (distribˡ a (zeta (lo f) b) (zeta (hi f) b)))

mobius-scale : ∀ {n} a (f : Table n) → mobius (λ b → a * f b) ≐ (λ b → a * mobius f b)
mobius-scale {zero} a f [] = refl
mobius-scale {suc n} a f (false ∷ b) = mobius-scale a (lo f) b
mobius-scale {suc n} a f (true ∷ b) = trans (+-cong (mobius-scale a (hi f) b) (-‿cong (mobius-scale a (lo f) b)))
  (solve 3 (λ a x y → a :* x :+ :- (a :* y) := a :* (x :+ :- y)) refl a (mobius (hi f) b) (mobius (lo f) b))

-- Round trips.
mobius∘zeta : ∀ {n} (w : Table n) → mobius (zeta w) ≐ w
mobius∘zeta {zero} w [] = refl
mobius∘zeta {suc n} w (false ∷ b) = mobius∘zeta (lo w) b
mobius∘zeta {suc n} w (true ∷ b) = begin
  mobius (λ x → zeta (lo w) x + zeta (hi w) x) b - mobius (zeta (lo w)) b
    ≈⟨ +-cong (mobius-+ (zeta (lo w)) (zeta (hi w)) b) (-‿cong (mobius∘zeta (lo w) b)) ⟩
  (mobius (zeta (lo w)) b + mobius (zeta (hi w)) b) - lo w b
    ≈⟨ +-cong (+-cong (mobius∘zeta (lo w) b) (mobius∘zeta (hi w) b)) refl ⟩
  (lo w b + hi w b) - lo w b
    ≈⟨ solve 2 (λ a c → (a :+ c) :+ :- a := c) refl (lo w b) (hi w b) ⟩
  hi w b ∎

zeta∘mobius : ∀ {n} (w : Table n) → zeta (mobius w) ≐ w
zeta∘mobius {zero} w [] = refl
zeta∘mobius {suc n} w (false ∷ b) = zeta∘mobius (lo w) b
zeta∘mobius {suc n} w (true ∷ b) = begin
  zeta (mobius (lo w)) b + zeta (λ x → mobius (hi w) x - mobius (lo w) x) b
    ≈⟨ +-cong refl (trans (zeta-+ (mobius (hi w)) (λ x → - mobius (lo w) x) b)
                         (+-cong refl (trans (zeta-neg (mobius (lo w)) b) (-‿cong refl)))) ⟩
  zeta (mobius (lo w)) b + (zeta (mobius (hi w)) b - zeta (mobius (lo w)) b)
    ≈⟨ +-cong (zeta∘mobius (lo w) b) (+-cong (zeta∘mobius (hi w) b) (-‿cong (zeta∘mobius (lo w) b))) ⟩
  lo w b + (hi w b - lo w b)
    ≈⟨ solve 2 (λ a c → a :+ (c :+ :- a) := c) refl (lo w b) (hi w b) ⟩
  hi w b ∎
  where
  zeta-neg : ∀ {m} (f : Table m) → zeta (λ x → - f x) ≐ (λ x → - zeta f x)
  zeta-neg f b′ = trans (zeta-cong (λ x → sym (neg-as-scale (f x))) b′)
    (trans (zeta-scale (- 1#) f b′) (neg-as-scale′ (zeta f b′)))
    where
    neg-as-scale : ∀ y → (- 1#) * y ≈ - y
    neg-as-scale y = RingP.-1*x≈-x y
    neg-as-scale′ : ∀ y → (- 1#) * y ≈ - y
    neg-as-scale′ = neg-as-scale

-- Evaluation of a coefficient table: Σ_S c_S Π_{i∈S} r_i.
monoEval : ∀ {n} → Table n → Vec Carrier n → Carrier
monoEval {zero} c [] = c []
monoEval {suc n} c (r ∷ rs) = monoEval (lo c) rs + r * monoEval (hi c) rs

-- The multilinear extension of the zeta transform is the monomial evaluation.
mle-zeta : ∀ {n} (c : Table n) (rs : Vec Carrier n) → mle (zeta c) rs ≈ monoEval c rs
mle-zeta {zero} c [] = refl
mle-zeta {suc n} c (r ∷ rs) = begin
  (1# - r) * mle (zeta (lo c)) rs + r * mle (λ x → zeta (lo c) x + zeta (hi c) x) rs
    ≈⟨ +-cong (*-cong refl (mle-zeta (lo c) rs)) (*-cong refl (trans (mle-+ (zeta (lo c)) (zeta (hi c)) rs) (+-cong (mle-zeta (lo c) rs) (mle-zeta (hi c) rs)))) ⟩
  (1# - r) * A + r * (A + B)
    ≈⟨ solve 3 (λ r a b → (con (+ 1) :+ :- r) :* a :+ r :* (a :+ b) := a :+ r :* b) refl r A B ⟩
  A + r * B ∎
  where A = monoEval (lo c) rs
        B = monoEval (hi c) rs

-- Restriction of the first variable.
zeta-restrict-false : ∀ {n} (w : Table (suc n)) b → zeta w (false ∷ b) ≈ zeta (lo w) b
zeta-restrict-false w b = refl
zeta-restrict-true : ∀ {n} (w : Table (suc n)) b → zeta w (true ∷ b) ≈ zeta (lo w) b + zeta (hi w) b
zeta-restrict-true w b = refl
mobius-restrict-false : ∀ {n} (w : Table (suc n)) b → mobius w (false ∷ b) ≈ mobius (lo w) b
mobius-restrict-false w b = refl
mobius-restrict-true : ∀ {n} (w : Table (suc n)) b → mobius w (true ∷ b) ≈ mobius (hi w) b - mobius (lo w) b
mobius-restrict-true w b = refl
monoEval-restrict-0 : ∀ {n} (c : Table (suc n)) rs → monoEval c (0# ∷ rs) ≈ monoEval (lo c) rs
monoEval-restrict-0 c rs = trans (+-cong refl (zeroˡ _)) (+-identityʳ _)
monoEval-restrict-1 : ∀ {n} (c : Table (suc n)) rs → monoEval c (1# ∷ rs) ≈ monoEval (lo c) rs + monoEval (hi c) rs
monoEval-restrict-1 c rs = +-cong refl (*-identityˡ _)
