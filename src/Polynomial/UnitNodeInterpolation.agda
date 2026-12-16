{-# OPTIONS --safe --without-K #-}
-- Lagrange–Newton interpolation at unit-separated nodes over any commutative ring.
-- Given nodes a₁, …, a_n with a_j − a_i a unit (i < j) and values y₁, …, y_n there is a polynomial P with fewer than n
-- coefficients and P(a_i) = y_i (`interp`); by `Polynomial.UnitNodeVanishing.zero-of-values` it is unique.
-- Newton step: P = P₁ + c·B, with P₁ interpolating the earlier nodes, B = Π (X − b) over them, and c = (y − P₁(a))·B(a)⁻¹.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.UnitNodeInterpolation {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (minus)
open import Polynomial.UnitNodeVanishing R using (Unit; Sep; sep-nil; sep-cons; Lt; eval-minus; coeff-minus)
open CommutativeRing R using (Carrier; 0#; 1#; _+_; _*_; -_; _≈_; refl; sym; trans; zeroˡ; zeroʳ)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; *-assoc to *ᴿ-assoc; *-comm to *ᴿ-comm; +-inverseʳ to +-inverseʳᴿ;
            +-comm to +ᴿ-comm; +-identityˡ to +ᴿ-identityˡ; +-identityʳ to +ᴿ-identityʳ; *-identityʳ to *ᴿ-identityʳ;
            +-assoc to +ᴿ-assoc)
open import Level using (_⊔_)
import Relation.Binary.PropositionalEquality as ≡
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; length; map)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R) as RR

-- Units: closed under product and negation.
Unit-* : ∀ {x y} → Unit x → Unit y → Unit (x * y)
Unit-* {x} {y} (x′ , xx) (y′ , yy) = x′ * y′ , trans (S.solve 4 (λ x y x′ y′ → (x :* y) :* (x′ :* y′) := (x :* x′) :* (y :* y′)) refl x y x′ y′) (trans (*ᴿ-cong xx yy) (CommutativeRing.*-identityʳ R 1#))

Unit-flip : ∀ {a b} → Unit (b + (- a)) → Unit (a + (- b))
Unit-flip {a} {b} (v , e) = - v , trans (S.solve 3 (λ a b v → (a :+ :- b) :* (:- v) := (b :+ :- a) :* v) refl a b v) e

-- B = Π (X − b).
Bprod : List Carrier → Poly
Bprod []       = const 1#
Bprod (b ∷ bs) = minus b *ₚ Bprod bs

Unit-cong : ∀ {x y} → x ≈ y → Unit x → Unit y
Unit-cong e (v , xv) = v , trans (*ᴿ-cong (sym e) refl) xv

-- B(a) is a unit when a − b is a unit for every node b.
unit-Bprod : ∀ a bs → All (λ b → Unit (a + (- b))) bs → Unit (eval (Bprod bs) a)
unit-Bprod a [] [] = 1# , trans (*ᴿ-cong (eval-const 1# a) refl) (*ᴿ-identityʳ 1#)
unit-Bprod a (b ∷ bs) (u ∷ us) = Unit-cong (sym (trans (eval-* (minus b) (Bprod bs) a) (*ᴿ-cong (eval-minus b a) refl)))
  (Unit-* u (unit-Bprod a bs us))

-- B vanishes at each of its nodes.
scale-roots : ∀ b P xs → All (λ x → eval P x ≈ 0#) xs → All (λ x → eval (minus b *ₚ P) x ≈ 0#) xs
scale-roots b P [] [] = []
scale-roots b P (x ∷ xs) (z ∷ zs) = trans (eval-* (minus b) P x) (trans (*ᴿ-cong refl z) (zeroʳ _)) ∷ scale-roots b P xs zs

roots : ∀ bs → All (λ b → eval (Bprod bs) b ≈ 0#) bs
roots [] = []
roots (b ∷ bs) = head ∷ scale-roots b (Bprod bs) bs (roots bs)
  where
  head : eval (minus b *ₚ Bprod bs) b ≈ 0#
  head = trans (eval-* (minus b) (Bprod bs) b) (trans (*ᴿ-cong (trans (eval-minus b b) (CommutativeRing.-‿inverseʳ R b)) refl) (zeroˡ _))

------------------------------------------------------------------------
-- Coefficient bounds.

Lt-cong : ∀ {n p q} → p ≈ₚ q → Lt n p → Lt n q
Lt-cong e lt i n≤i = trans (sym (at e i)) (lt i n≤i)

Lt-+ : ∀ {n p q} → Lt n p → Lt n q → Lt n (p +ₚ q)
Lt-+ {p = p} {q} lp lq i n≤i = trans (coeff-+ p q i) (trans (+ᴿ-cong (lp i n≤i) (lq i n≤i)) (+ᴿ-identityʳ 0#))

Lt-· : ∀ {n} a {p} → Lt n p → Lt n (a · p)
Lt-· a {p} lp i n≤i = trans (coeff-· a p i) (trans (*ᴿ-cong refl (lp i n≤i)) (zeroʳ a))

Lt-mono : ∀ {m n p} → m ≤ n → Lt m p → Lt n p
Lt-mono m≤n lp i n≤i = lp i (NP.≤-trans m≤n n≤i)

Lt-minus : ∀ n a q → Lt n q → Lt (suc n) (q *ₚ minus a)
Lt-minus n a q lq zero ()
Lt-minus n a q lq (suc k) (s≤s n≤k) =
  trans (coeff-minus q a k) (trans (+ᴿ-cong (*ᴿ-cong refl (lq (suc k) (NP.≤-step n≤k))) (lq k n≤k)) (trans (+ᴿ-cong (zeroʳ _) refl) (+ᴿ-identityˡ 0#)))

Lt-Bprod : ∀ bs → Lt (suc (length bs)) (Bprod bs)
Lt-Bprod [] (suc i) _ = refl
Lt-Bprod (b ∷ bs) = Lt-cong (*-comm (Bprod bs) (minus b)) (Lt-minus (suc (length bs)) b (Bprod bs) (Lt-Bprod bs))

------------------------------------------------------------------------
-- Interpolation (Newton form).

-- A node with its prescribed value.
Datum : Set c
Datum = Carrier × Carrier

nodes : List Datum → List Carrier
nodes = map proj₁

Fits : Poly → List Datum → Set (c ⊔ ℓ)
Fits P = All (λ d → eval P (proj₁ d) ≈ proj₂ d)

roots-pairs : ∀ ps → All (λ d → eval (Bprod (nodes ps)) (proj₁ d) ≈ 0#) ps
roots-pairs ps = AllP.map⁻ (roots (nodes ps))

-- Adding c·B for a B vanishing at the old nodes preserves their values.
fits-add : ∀ P B k ps → All (λ d → eval B (proj₁ d) ≈ 0#) ps → Fits P ps → Fits (P +ₚ k · B) ps
fits-add P B k [] [] [] = []
fits-add P B k ((x , y) ∷ ps) (z ∷ zs) (f ∷ fs) =
  trans (eval-+ P (k · B) x) (trans (+ᴿ-cong f (trans (eval-· k B x) (trans (*ᴿ-cong refl z) (zeroʳ k)))) (+ᴿ-identityʳ y)) ∷ fits-add P B k ps zs fs

-- The sum of P and c·B takes the prescribed value at a new node where B is a unit.
fits-new : ∀ P B a y w → eval B a * w ≈ 1# → eval P a + ((y + (- eval P a)) * w) * eval B a ≈ y
fits-new P B a y w bw = trans (+ᴿ-cong refl (trans (*ᴿ-assoc _ w _) (trans (*ᴿ-cong refl (trans (*ᴿ-comm w _) bw)) (*ᴿ-identityʳ _))))
  (S.solve 2 (λ p y → p :+ (y :+ :- p) := y) refl (eval P a) y)

interp : ∀ ps → Sep (nodes ps) → Σ Poly (λ P → Lt (length ps) P × Fits P ps)
interp [] sep-nil = [] , (λ i _ → refl) , []
interp ((a , y) ∷ ps) (sep-cons units sep) = step (interp ps sep)
  where
  B = Bprod (nodes ps)

  step : Σ Poly (λ P → Lt (length ps) P × Fits P ps) → Σ Poly (λ P → Lt (suc (length ps)) P × Fits P ((a , y) ∷ ps))
  step (P₁ , lt₁ , fit₁) = finish (unit-Bprod a (nodes ps) (All.map Unit-flip units))
    where
    finish : Unit (eval B a) → Σ Poly (λ P → Lt (suc (length ps)) P × Fits P ((a , y) ∷ ps))
    finish (w , bw) = P , lt , new ∷ fits-add P₁ B k ps (roots-pairs ps) fit₁
      where
      k = (y + (- eval P₁ a)) * w
      P = P₁ +ₚ k · B
      lt : Lt (suc (length ps)) P
      lt = Lt-+ {p = P₁} {q = k · B} (Lt-mono {p = P₁} (NP.n≤1+n (length ps)) lt₁) (Lt-· k {B} (≡.subst (λ n → Lt (suc n) B) (LP.length-map proj₁ ps) (Lt-Bprod (nodes ps))))
      new : eval P a ≈ y
      new = trans (eval-+ P₁ (k · B) a) (trans (+ᴿ-cong refl (eval-· k B a)) (fits-new P₁ B a y w bw))
