{-# OPTIONS --safe --without-K #-}
-- The mixed-radix basis b_(u,v) = G^u · X^v, G = Π_{a∈S}(X − a), |S| = s, over any commutative ring.
--   * b_(u,v) is monic of degree s·u + v (`mrb-monic`): coefficients above vanish, the coefficient at s·u + v is 1;
--   * for every node a ∈ S the Hasse jets of b_(u,v) at a of order < u vanish (`mrb-jet-below`), by
--     `Polynomial.HermiteJets.jet-below` since (X − a) ∣ G.
-- Distinct (u,v) with v < s have distinct leading exponents s·u + v, so the family is triangular with respect to degree;
-- see the multiplicity-code note, §3 "Simpler constructive specialization: mixed-radix monic basis".
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MixedRadixBasis {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (minus; pow; taylor; plus; compose-cong)
open import Polynomial.UnitNodeVanishing R using (Lt; coeff-minus; Unit; Sep; sep-nil; sep-cons; eval-minus)
open import Polynomial.UnitNodeInterpolation R using (Bprod; Lt-+; Lt-·; Lt-cong; Lt-mono; Lt-minus; Unit-*; Unit-flip; Unit-cong; unit-Bprod)
import Polynomial.HermiteJets R as HJ
open CommutativeRing R using (Carrier; 0#; 1#; _+_; _*_; -_; _≈_; refl; sym; trans; zeroˡ; zeroʳ)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; +-identityʳ to +ᴿ-identityʳ; +-identityˡ to +ᴿ-identityˡ)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.All using (All) renaming (_∷_ to _∷ᴬ_; [] to []ᴬ)
import Relation.Binary.PropositionalEquality as ≡
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (Σ; _×_; proj₁; proj₂)
open import Data.Product.Base using () renaming (_,_ to _,,_)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_)

-- Degree exactly n, leading coefficient 1.
record Monic (n : ℕ) (p : Poly) : Set ℓ where
  constructor _,_
  field
    below : Lt (suc n) p
    top   : coeff p n ≈ 1#
open Monic

Monic-cong : ∀ {n p q} → p ≈ₚ q → Monic n p → Monic n q
Monic-cong e (lt , one) = Lt-cong e lt , trans (sym (at e _)) one

Monic-deg : ∀ {n m p} → n ≡.≡ m → Monic n p → Monic m p
Monic-deg ≡.refl mp = mp

Monic-minus : ∀ {n} a {p} → Monic n p → Monic (suc n) (p *ₚ minus a)
Monic-minus {n} a {p} (lt , one) = Lt-minus (suc n) a p lt , trans (coeff-minus p a n)
  (trans (+ᴿ-cong (trans (*ᴿ-cong refl (lt (suc n) NP.≤-refl)) (zeroʳ _)) one) (+ᴿ-identityˡ 1#))

Monic-X : ∀ {n p} → Monic n p → Monic (suc n) (X *ₚ p)
Monic-X {n} {p} (lt , one) = Monic-cong (≈-sym (X-shift p)) (lt′ , one)
  where
  lt′ : Lt (suc (suc n)) (0# ∷ p)
  lt′ zero ()
  lt′ (suc k) (ℕ.s≤s le) = lt k le

Monic-one : Monic 0 (const 1#)
Monic-one = (λ { zero () ; (suc i) _ → refl }) , refl

Monic-Xpow : ∀ v {q n} → Monic n q → Monic (v ℕ.+ n) (pow X v *ₚ q)
Monic-Xpow zero {q} mq = Monic-cong {p = q} {q = pow X 0 *ₚ q} (≈-sym (*-identityˡ q)) mq
Monic-Xpow (suc v) {q} mq = Monic-cong {p = X *ₚ (pow X v *ₚ q)} (≈-sym (*-assoc X (pow X v) q)) (Monic-X (Monic-Xpow v mq))

Monic-Bprod : ∀ {m p} → Monic m p → ∀ bs → Monic (m ℕ.+ length bs) (p *ₚ Bprod bs)
Monic-Bprod {m} {p} mp [] = Monic-cong {p = p} {q = p *ₚ Bprod []} (≈-sym (*-identityʳ p)) (Monic-deg {p = p} (≡.sym (NP.+-identityʳ m)) mp)
Monic-Bprod {m} {p} mp (b ∷ bs) = Monic-cong {p = (p *ₚ Bprod bs) *ₚ minus b} {q = p *ₚ Bprod (b ∷ bs)} (≈-sym rearr)
  (Monic-deg {p = (p *ₚ Bprod bs) *ₚ minus b} (≡.sym (NP.+-suc m (length bs))) (Monic-minus b (Monic-Bprod mp bs)))
  where
  rearr : p *ₚ Bprod (b ∷ bs) ≈ₚ (p *ₚ Bprod bs) *ₚ minus b
  rearr = P.solve 3 (λ p g h → p :* (g :* h) := (p :* h) :* g) ≈-refl p (minus b) (Bprod bs)

Monic-Gpow : ∀ as u → Monic (u ℕ.* length as) (pow (Bprod as) u)
Monic-Gpow as zero = Monic-one
Monic-Gpow as (suc u) = Monic-cong {p = pow (Bprod as) u *ₚ Bprod as} (*-comm (pow (Bprod as) u) (Bprod as))
  (Monic-deg {p = pow (Bprod as) u *ₚ Bprod as} (NP.+-comm (u ℕ.* length as) (length as)) (Monic-Bprod (Monic-Gpow as u) as))

-- The mixed-radix basis element G^u X^v is monic of degree u·s + v.
mrb : ℕ → ℕ → List Carrier → Poly
mrb u v as = pow X v *ₚ pow (Bprod as) u

mrb-monic : ∀ as u v → Monic (v ℕ.+ u ℕ.* length as) (mrb u v as)
mrb-monic as u v = Monic-Xpow v (Monic-Gpow as u)

-- Each node divides G: Bprod as ≈ (X − a)·H, with H = Π over the other nodes.
node-divides : ∀ as a → Any (a ≈_) as → Σ Poly (λ H → Bprod as ≈ₚ minus a *ₚ H)
node-divides [] a ()
node-divides (b ∷ bs) a (here a≈b) = Bprod bs ,, *-cong (minus-cong (sym a≈b)) ≈-refl
  where minus-cong : ∀ {x y} → x ≈ y → minus x ≈ₚ minus y
        minus-cong e = cons-cong (CommutativeRing.-‿cong R e) ≈-refl
node-divides (b ∷ bs) a (there a∈) with node-divides bs a a∈
... | H ,, split = minus b *ₚ H ,, ≈-trans (*-cong {minus b} {minus b} {Bprod bs} {minus a *ₚ H} ≈-refl split)
  (P.solve 3 (λ x y h → y :* (x :* h) := x :* (y :* h)) ≈-refl (minus a) (minus b) H)

-- Hasse jets of G^u·X^v of order < u vanish at every node.
mrb-jet-below : ∀ as a → Any (a ≈_) as → ∀ u v k → k < u → coeff (taylor a (mrb u v as)) k ≈ 0#
mrb-jet-below as a a∈ u v k k<u with node-divides as a a∈
... | H ,, split = trans (at (compose-cong (plus a) (*-comm (pow X v) (pow (Bprod as) u))) k) (HJ.jet-below a (Bprod as) H split u (pow X v) k k<u)

-- Diagonal block: the order-u jet of G^u·X^v at a node is H(a)^u·a^v, where H = G/(X − a).
mrb-jet-at : ∀ as a → (a∈ : Any (a ≈_) as) → ∀ u v →
  Σ Poly (λ H → coeff (taylor a (mrb u v as)) u ≈ eval (pow H u) a * eval (pow X v) a)
mrb-jet-at as a a∈ u v with node-divides as a a∈
... | H ,, split = H ,, trans (at (compose-cong (plus a) (*-comm (pow X v) (pow (Bprod as) u))) u) (HJ.jet-at a (Bprod as) H split u (pow X v))

-- With unit-separated nodes the cofactor H = G/(X − a) takes a unit value at a (H(a) = G′(a)).
unit-of-member : ∀ b {as a} → All (λ x → Unit (x + (- b))) as → Any (a ≈_) as → Unit (a + (- b))
unit-of-member b (u ∷ᴬ us) (here a≈x) = Unit-cong (+ᴿ-cong (sym a≈x) refl) u
unit-of-member b (u ∷ᴬ us) (there a∈) = unit-of-member b us a∈

node-divides-unit : ∀ {as} a → Sep as → Any (a ≈_) as →
  Σ Poly (λ H → Bprod as ≈ₚ minus a *ₚ H × Unit (eval H a))
node-divides-unit a sep-nil ()
node-divides-unit {b ∷ bs} a (sep-cons us sep) (here a≈b) =
  Bprod bs ,, *-cong (minus-cong (sym a≈b)) ≈-refl ,,
  unit-Bprod a bs (all-flip us)
  where
  minus-cong : ∀ {x y} → x ≈ y → minus x ≈ₚ minus y
  minus-cong e = cons-cong (CommutativeRing.-‿cong R e) ≈-refl
  all-flip : ∀ {xs} → All (λ x → Unit (x + (- b))) xs → All (λ x → Unit (a + (- x))) xs
  all-flip []ᴬ = []ᴬ
  all-flip (u ∷ᴬ us′) = Unit-flip (Unit-cong (+ᴿ-cong refl (CommutativeRing.-‿cong R (sym a≈b))) u) ∷ᴬ all-flip us′
node-divides-unit {b ∷ bs} a (sep-cons us sep) (there a∈) with node-divides-unit a sep a∈
... | H ,, split ,, unit = minus b *ₚ H ,,
  ≈-trans (*-cong {minus b} {minus b} {Bprod bs} {minus a *ₚ H} ≈-refl split)
    (P.solve 3 (λ x y h → y :* (x :* h) := x :* (y :* h)) ≈-refl (minus a) (minus b) H) ,,
  Unit-cong (sym (trans (eval-* (minus b) H a) (*ᴿ-cong (eval-minus b a) refl)))
    (Unit-* (unit-of-member b us a∈) unit)

unit-pow : ∀ {H a} → Unit (eval H a) → ∀ u → Unit (eval (pow H u) a)
unit-pow uh zero = Unit-cong (sym (eval-const 1# _)) (1# ,, CommutativeRing.*-identityʳ R 1#)
unit-pow {H} {a} uh (suc u) = Unit-cong (sym (eval-* H (pow H u) a)) (Unit-* uh (unit-pow uh u))

-- Diagonal jet of G^u X^v at a node: (a unit) · aᵛ.
mrb-jet-diag : ∀ {as} a → Sep as → Any (a ≈_) as → ∀ u v →
  Σ Carrier (λ h → Unit h × coeff (taylor a (mrb u v as)) u ≈ h * eval (pow X v) a)
mrb-jet-diag {as} a sep a∈ u v with node-divides-unit a sep a∈
... | H ,, split ,, unit = eval (pow H u) a ,, unit-pow unit u ,,
  trans (at (compose-cong (plus a) (*-comm (pow X v) (pow (Bprod as) u))) u) (HJ.jet-at a (Bprod as) H split u (pow X v))

-- The cofactor value is the same for all (u, v): coeff u of the jet of G^u X^v is H(a)^u · aᵛ for one cofactor H.
mrb-jet-diag′ : ∀ {as} a → Sep as → Any (a ≈_) as →
  Σ Poly (λ H → Unit (eval H a) × (∀ u v → coeff (taylor a (mrb u v as)) u ≈ eval (pow H u) a * eval (pow X v) a))
mrb-jet-diag′ {as} a sep a∈ with node-divides-unit a sep a∈
... | H ,, split ,, unit = H ,, unit ,, λ u v →
  trans (at (compose-cong (plus a) (*-comm (pow X v) (pow (Bprod as) u))) u) (HJ.jet-at a (Bprod as) H split u (pow X v))
