{-# OPTIONS --safe --without-K #-}
-- A polynomial with fewer than Σ mᵢ coefficients whose Hasse jets of order mᵢ vanish at nodes aᵢ with pairwise unit
-- differences is zero (`zero-of-jets`), over any commutative ring. Multiplicity-m version of
-- `Polynomial.UnitNodeVanishing.zero-of-values` (m = 1: jet of order 1 is the value).
-- Proof: vanishing jets give p = q·(X − a)^m (`Polynomial.ListTaylor.jet⇒divides`); the monic factor lowers the coefficient
-- bound by m (`Lt-factor-pow`); the jets of q at another node b vanish because taylor_b (X − a)^m has a unit constant
-- coefficient (b − a)^m, and a power series with unit constant term cancels from a vanishing low part (`cancel-low`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.JetVanishing {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R
open import Polynomial.UnitNodeVanishing R using (Unit; Lt; Lt-factor; unit-cancel; eval-minus)
open import Polynomial.UnitNodeInterpolation R using (Unit-*; Unit-cong)
open import Polynomial.HermiteJets R using (coeff0-taylor′)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality as ≡
open CommutativeRing R using (Carrier; 0#; 1#; _+_; _*_; -_; _≈_; refl; sym; trans; zeroˡ; zeroʳ)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; +-identityʳ to +ᴿ-identityʳ)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R)

-- If g has vanishing coefficients up to index i, so does p·g.
low-prod : ∀ p g i → (∀ j → j ≤ i → coeff g j ≈ 0#) → coeff (p *ₚ g) i ≈ 0#
low-prod [] g i z = refl
low-prod (a ∷ p) g i z = trans (coeff-*-cons a p g i) (trans (+ᴿ-cong (trans (*ᴿ-cong refl (z i NP.≤-refl)) (zeroʳ a)) (rest i z)) (+ᴿ-identityʳ 0#))
  where
  rest : ∀ i → (∀ j → j ≤ i → coeff g j ≈ 0#) → coeff (0# ∷ p *ₚ g) i ≈ 0#
  rest zero _ = refl
  rest (suc i) z = low-prod p g i (λ j j≤i → z j (NP.m≤n⇒m≤1+n j≤i))

low-tail : ∀ p g n → (∀ k → k < n → coeff g k ≈ 0#) → coeff (0# ∷ p *ₚ g) n ≈ 0#
low-tail p g zero _ = refl
low-tail p g (suc n) z = low-prod p g n (λ j j≤n → z j (s≤s j≤n))

-- A unit constant term cancels from a vanishing low part.
cancel-low : ∀ a p g n → Unit a → (∀ k → k < n → coeff g k ≈ 0#) → coeff ((a ∷ p) *ₚ g) n ≈ 0# → coeff g n ≈ 0#
cancel-low a p g n u z e = unit-cancel {x = coeff g n} {u = a} u (trans (CommutativeRing.*-comm R _ _) agn)
  where
  agn : a * coeff g n ≈ 0#
  agn = trans (sym (+ᴿ-identityʳ _)) (trans (+ᴿ-cong refl (sym (low-tail p g n z))) (trans (sym (coeff-*-cons a p g n)) e))

-- The first m coefficients of f·g vanish and f has a unit constant term: the first m coefficients of g vanish.
cancel-prefix : ∀ f g m → Unit (hd f) → (∀ k → k < m → coeff (f *ₚ g) k ≈ 0#) → ∀ k → k < m → coeff g k ≈ 0#
cancel-prefix f g m u z = prefix m (NP.≤-refl) 
  where
  prefix : ∀ n → n ≤ m → ∀ k → k < n → coeff g k ≈ 0#
  prefix zero _ k ()
  prefix (suc n) n<m k (s≤s k≤n) with NP.m≤n⇒m<n∨m≡n k≤n
  ... | inj₁ k<n = prefix n (NP.<⇒≤ n<m) k k<n
  ... | inj₂ ≡.refl = cancel-low (hd f) (tl f) g k u (prefix n (NP.<⇒≤ n<m)) (trans (sym (at (*-cong (split f) ≈-refl) k)) (z k n<m))

-- The monic factor (X − a)^m lowers the coefficient bound by m.
Lt-factor-pow : ∀ a m n q → Lt (m ℕ.+ n) (q *ₚ pow (minus a) m) → Lt n q
Lt-factor-pow a zero n q lt = λ i n≤i → trans (sym (at (*-identityʳ q) i)) (lt i n≤i)
Lt-factor-pow a (suc m) n q lt = Lt-factor-pow a m n q (Lt-factor (m ℕ.+ n) a (q *ₚ pow (minus a) m) (λ i l → trans (sym (at rearr i)) (lt i l)))
  where
  rearr : q *ₚ (minus a *ₚ pow (minus a) m) ≈ₚ (q *ₚ pow (minus a) m) *ₚ minus a
  rearr = P.solve 3 (λ q g h → q :* (g :* h) := (q :* h) :* g) ≈-refl q (minus a) (pow (minus a) m)

-- (b − a)^m is a unit when b − a is.
unit-pow : ∀ a b m → Unit (b + (- a)) → Unit (eval (pow (minus a) m) b)
unit-pow a b zero u = 1# , trans (*ᴿ-cong (eval-const 1# b) refl) (CommutativeRing.*-identityʳ R 1#)
unit-pow a b (suc m) u = Unit-cong (sym (trans (eval-* (minus a) (pow (minus a) m) b) (*ᴿ-cong (eval-minus a b) refl))) (Unit-* u (unit-pow a b m u))

-- Jets of the cofactor at another node.
Jets : Carrier → ℕ → Poly → Set ℓ
Jets b m p = ∀ k → k < m → coeff (taylor b p) k ≈ 0#

factor-jets : ∀ a m b m′ p q → Unit (b + (- a)) → p ≈ₚ q *ₚ pow (minus a) m → Jets b m′ p → Jets b m′ q
factor-jets a m b m′ p q u e z = cancel-prefix f (taylor b q) m′ unit-f z′
  where
  f = taylor b (pow (minus a) m)
  unit-f : Unit (hd f)
  unit-f = Unit-cong (sym (coeff0-taylor′ b (pow (minus a) m))) (unit-pow a b m u)
  prod : taylor b p ≈ₚ f *ₚ taylor b q
  prod = ≈-trans (compose-cong (plus b) e) (≈-trans (compose-* q (pow (minus a) m) (plus b)) (*-comm (taylor b q) f))
  z′ : ∀ k → k < m′ → coeff (f *ₚ taylor b q) k ≈ 0#
  z′ k k<m′ = trans (sym (at prod k)) (z k k<m′)

-- Nodes with multiplicities and pairwise unit differences (later nodes minus earlier ones).
Node : Set c
Node = Carrier × ℕ

Mass : List Node → ℕ
Mass []             = 0
Mass ((a , m) ∷ ns) = m ℕ.+ Mass ns

data SepM : List Node → Set (c ⊔ ℓ) where
  sep-nil  : SepM []
  sep-cons : ∀ {a m ns} → All (λ n → Unit (proj₁ n + (- a))) ns → SepM ns → SepM ((a , m) ∷ ns)

JetsAt : Poly → List Node → Set (c ⊔ ℓ)
JetsAt p = All (λ n → Jets (proj₁ n) (proj₂ n) p)

cofactor-jets : ∀ a m p q ns → All (λ n → Unit (proj₁ n + (- a))) ns → p ≈ₚ q *ₚ pow (minus a) m → JetsAt p ns → JetsAt q ns
cofactor-jets a m p q [] [] e [] = []
cofactor-jets a m p q ((b , m′) ∷ ns) (u ∷ us) e (z ∷ zs) = factor-jets a m b m′ p q u e z ∷ cofactor-jets a m p q ns us e zs

zero-of-jets : ∀ ns → SepM ns → ∀ p → Lt (Mass ns) p → JetsAt p ns → p ≈ₚ []
zero-of-jets [] sep-nil p lt [] = coeffs (λ k → lt k z≤n)
zero-of-jets ((a , m) ∷ ns) (sep-cons units sep) p lt (z ∷ zs) = finish (jet⇒divides a p m z)
  where
  finish : pow (minus a) m ∣ p → p ≈ₚ []
  finish d = ≈-trans e (≈-trans (*-cong qz ≈-refl) (zero-* (pow (minus a) m) ≈-refl))
    where
    q = _∣_.quotient d
    e : p ≈ₚ q *ₚ pow (minus a) m
    e = _∣_.equation d
    ltq : Lt (Mass ns) q
    ltq = Lt-factor-pow a m (Mass ns) q (λ i l → trans (at (≈-sym e) i) (lt i l))
    qz : q ≈ₚ []
    qz = zero-of-jets ns sep q ltq (cofactor-jets a m p q ns units e zs)
