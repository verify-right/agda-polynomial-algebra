{-# OPTIONS --safe --without-K #-}
-- Boolean polynomial normal forms over a commutative ring R.
--
-- R[x₀..x_{n−1}]/(xᵢ² − xᵢ) has the coefficient tables `Table n` of `Polynomial.MultilinearTransform` as normal forms.
-- On points with every coordinate idempotent (r*r ≈ r; in particular on the Boolean cube) the quotient is computed by
--   * `_⊕_`, `monoEval-⊕`           : addition of tables (pointwise);
--   * `bmul`, `monoEval-bmul`       : the product of tables, (c·d)_S = Σ_{A∪B=S} c_A d_B, evaluating to the product;
--   * `reduce`, `reduce-eval`       : reduction of a polynomial in `Polynomial.Multivariate` modulo xᵢ² = xᵢ
--                                     (xᵢ^k ↦ xᵢ for k ≥ 1), evaluating to the polynomial itself;
--   * `mono-mul`, `mono-idem`       : the monomial of S times the monomial of T is the monomial of S ∪ T, so every monomial is idempotent.
-- Together with `mobius∘zeta` this is the ring-generic form of the ℚ-specific `Arithmetic.CubeMultilinear`.
-- Reference: R. O'Donnell, Analysis of Boolean Functions, §1.2–1.4 (multilinear representation, Möbius inversion on the cube).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.BooleanQuotient {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using () renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; zipWith)
import Relation.Binary.PropositionalEquality as ≡
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
import Data.List.Base as L
import Algebra.Morphism.Construct.Identity as Id
open import Polynomial.Multilinear R using (Table; indicator)
open import Polynomial.MultilinearTransform R using (lo; hi; _≐_; monoEval)
open import Polynomial.Multivariate R using (Multi; Poly; module Eval)
open import Polynomial.IntegerSolver R using (solve; _:+_; _:*_; _:=_; :-_; con)
open import Relation.Binary.Reasoning.Setoid setoid

-- An idempotent coordinate: r² = r.
Idem : Carrier → Set ℓ
Idem r = r * r ≈ r

------------------------------------------------------------------------
-- Sum and product of tables

zeroT : ∀ {n} → Table n
zeroT _ = 0#

infixl 6 _⊕_
_⊕_ : ∀ {n} → Table n → Table n → Table n
(c ⊕ d) b = c b + d b

monoEval-⊕ : ∀ {n} (c d : Table n) (rs : Vec Carrier n) → monoEval (c ⊕ d) rs ≈ monoEval c rs + monoEval d rs
monoEval-⊕ {zero} c d [] = refl
monoEval-⊕ {suc n} c d (r ∷ rs) = begin
  monoEval (lo c ⊕ lo d) rs + r * monoEval (hi c ⊕ hi d) rs
    ≈⟨ +-cong (monoEval-⊕ (lo c) (lo d) rs) (*-cong refl (monoEval-⊕ (hi c) (hi d) rs)) ⟩
  (a + b) + r * (a′ + b′)
    ≈⟨ solve 5 (λ a b r a′ b′ → (a :+ b) :+ r :* (a′ :+ b′) := (a :+ r :* a′) :+ (b :+ r :* b′)) refl a b r a′ b′ ⟩
  (a + r * a′) + (b + r * b′) ∎
  where a = monoEval (lo c) rs; b = monoEval (lo d) rs; a′ = monoEval (hi c) rs; b′ = monoEval (hi d) rs

monoEval-zero : ∀ {n} (rs : Vec Carrier n) → monoEval zeroT rs ≈ 0#
monoEval-zero [] = refl
monoEval-zero (r ∷ rs) = trans (+-cong (monoEval-zero rs) (trans (*-cong refl (monoEval-zero rs)) (zeroʳ r))) (+-identityʳ 0#)

-- (A + xB)(A′ + xB′) = AA′ + x(AB′ + BA′ + BB′) when x² = x.
bmul : ∀ {n} → Table n → Table n → Table n
bmul {zero} c d [] = c [] * d []
bmul {suc n} c d (false ∷ b) = bmul (lo c) (lo d) b
bmul {suc n} c d (true ∷ b) = (bmul (lo c) (hi d) ⊕ (bmul (hi c) (lo d) ⊕ bmul (hi c) (hi d))) b

monoEval-bmul : ∀ {n} (c d : Table n) {rs : Vec Carrier n} → All Idem rs →
  monoEval (bmul c d) rs ≈ monoEval c rs * monoEval d rs
monoEval-bmul {zero} c d {[]} [] = refl
monoEval-bmul {suc n} c d {r ∷ rs} (ir ∷ irs) = begin
  monoEval (bmul (lo c) (lo d)) rs + r * monoEval (bmul (lo c) (hi d) ⊕ (bmul (hi c) (lo d) ⊕ bmul (hi c) (hi d))) rs
    ≈⟨ +-cong (monoEval-bmul (lo c) (lo d) irs)
         (*-cong refl (trans (monoEval-⊕ _ _ rs)
            (+-cong (monoEval-bmul (lo c) (hi d) irs)
              (trans (monoEval-⊕ _ _ rs) (+-cong (monoEval-bmul (hi c) (lo d) irs) (monoEval-bmul (hi c) (hi d) irs)))))) ⟩
  A * A′ + r * (A * B′ + (B * A′ + B * B′))
    ≈⟨ solve 5 (λ a a′ b b′ r → a :* a′ :+ r :* (a :* b′ :+ (b :* a′ :+ b :* b′))
                              := (a :* a′ :+ r :* (a :* b′ :+ b :* a′)) :+ r :* (b :* b′))
         refl A A′ B B′ r ⟩
  (A * A′ + r * (A * B′ + B * A′)) + r * (B * B′)
    ≈⟨ +-cong refl (*-cong (sym ir) refl) ⟩
  (A * A′ + r * (A * B′ + B * A′)) + (r * r) * (B * B′)
    ≈⟨ solve 5 (λ a a′ b b′ r → (a :* a′ :+ r :* (a :* b′ :+ b :* a′)) :+ (r :* r) :* (b :* b′)
                              := (a :+ r :* b) :* (a′ :+ r :* b′))
         refl A A′ B B′ r ⟩
  (A + r * B) * (A′ + r * B′) ∎
  where A = monoEval (lo c) rs; A′ = monoEval (lo d) rs; B = monoEval (hi c) rs; B′ = monoEval (hi d) rs

------------------------------------------------------------------------
-- Reduction of polynomials modulo xᵢ² = xᵢ

module Ev = Eval R (λ x → x) (Id.isRingHomomorphism rawRing refl)

-- The table of a polynomial: constant term of the first variable, and the sum of the other coefficients (xᵏ = x).
reduce : ∀ n → Poly n → Table n
reduceLo reduceHi reduceTail : ∀ n → L.List (Poly n) → Table n
reduce zero p [] = p
reduce (suc n) p (false ∷ b) = reduceLo n p b
reduce (suc n) p (true ∷ b) = reduceTail n p b
reduceLo n L.[] = zeroT
reduceLo n (a L.∷ q) = reduce n a
reduceHi n L.[] = zeroT
reduceHi n (a L.∷ q) = reduce n a ⊕ reduceHi n q
reduceTail n L.[] = zeroT
reduceTail n (a L.∷ q) = reduceHi n q

-- Evaluation at idempotent points agrees.
reduce-eval : ∀ {n} (p : Poly n) {rs : Vec Carrier n} → All Idem rs →
  Ev.ev n p (lookup rs) ≈ monoEval (reduce n p) rs
reduce-eval {zero} p {[]} [] = refl
reduce-eval {suc n} p {r ∷ rs} (ir ∷ irs) = go p
  where
  -- x·(evaluation of the tail) = x·(sum of reduced coefficients), since x² = x.
  tail : ∀ q → r * Ev.ev (suc n) q (lookup (r ∷ rs)) ≈ r * monoEval (reduceHi n q) rs
  tail L.[] = trans (zeroʳ r) (sym (trans (*-cong refl (monoEval-zero rs)) (zeroʳ r)))
  tail (a L.∷ q) = begin
    r * (ea + r * hq)
      ≈⟨ solve 3 (λ r e h → r :* (e :+ r :* h) := r :* e :+ (r :* r) :* h) refl r ea hq ⟩
    r * ea + (r * r) * hq
      ≈⟨ +-cong refl (*-cong ir refl) ⟩
    r * ea + r * hq
      ≈⟨ +-cong (*-cong refl (reduce-eval a irs)) (tail q) ⟩
    r * monoEval (reduce n a) rs + r * monoEval (reduceHi n q) rs
      ≈⟨ sym (trans (*-cong refl (monoEval-⊕ (reduce n a) (reduceHi n q) rs)) (distribˡ r _ _)) ⟩
    r * monoEval (reduce n a ⊕ reduceHi n q) rs ∎
    where ea = Ev.ev n a (lookup rs)
          hq = Ev.ev (suc n) q (lookup (r ∷ rs))
  go : ∀ q → Ev.ev (suc n) q (lookup (r ∷ rs)) ≈ monoEval (reduce (suc n) q) (r ∷ rs)
  go L.[] = sym (trans (+-cong (monoEval-zero rs) (trans (*-cong refl (monoEval-zero rs)) (zeroʳ r))) (+-identityʳ 0#))
  go (a L.∷ q) = +-cong (reduce-eval a irs) (tail q)

------------------------------------------------------------------------
-- Monomials: the product of monomials is the monomial of the union

bmul-zeroˡ : ∀ {n} (c d : Table n) → (∀ b → c b ≈ 0#) → bmul c d ≐ zeroT
bmul-zeroˡ {zero} c d z [] = trans (*-cong (z []) refl) (zeroˡ _)
bmul-zeroˡ {suc n} c d z (false ∷ b) = bmul-zeroˡ (lo c) (lo d) (λ y → z (false ∷ y)) b
bmul-zeroˡ {suc n} c d z (true ∷ b) =
  trans (+-cong (bmul-zeroˡ (lo c) (hi d) (λ y → z (false ∷ y)) b)
          (+-cong (bmul-zeroˡ (hi c) (lo d) (λ y → z (true ∷ y)) b) (bmul-zeroˡ (hi c) (hi d) (λ y → z (true ∷ y)) b)))
        (trans (+-cong refl (+-identityˡ 0#)) (+-identityˡ 0#))

bmul-zeroʳ : ∀ {n} (c d : Table n) → (∀ b → d b ≈ 0#) → bmul c d ≐ zeroT
bmul-zeroʳ {zero} c d z [] = trans (*-cong refl (z [])) (zeroʳ _)
bmul-zeroʳ {suc n} c d z (false ∷ b) = bmul-zeroʳ (lo c) (lo d) (λ y → z (false ∷ y)) b
bmul-zeroʳ {suc n} c d z (true ∷ b) =
  trans (+-cong (bmul-zeroʳ (lo c) (hi d) (λ y → z (true ∷ y)) b)
          (+-cong (bmul-zeroʳ (hi c) (lo d) (λ y → z (false ∷ y)) b) (bmul-zeroʳ (hi c) (hi d) (λ y → z (true ∷ y)) b)))
        (trans (+-cong refl (+-identityˡ 0#)) (+-identityˡ 0#))

private
  -- the three slots of the sum in `bmul`, one carrying the value and the others vanishing
  slot₁ : ∀ {x y z a} → x ≈ a → y ≈ 0# → z ≈ 0# → x + (y + z) ≈ a
  slot₁ ex ey ez = trans (+-cong ex (trans (+-cong ey ez) (+-identityˡ 0#))) (+-identityʳ _)
  slot₂ : ∀ {x y z a} → x ≈ 0# → y ≈ a → z ≈ 0# → x + (y + z) ≈ a
  slot₂ ex ey ez = trans (+-cong ex (trans (+-cong ey ez) (+-identityʳ _))) (+-identityˡ _)
  slot₃ : ∀ {x y z a} → x ≈ 0# → y ≈ 0# → z ≈ a → x + (y + z) ≈ a
  slot₃ ex ey ez = trans (+-cong ex (trans (+-cong ey ez) (+-identityˡ _))) (+-identityˡ _)

-- The monomial Π_{i∈S} xᵢ as a table.
monomial : ∀ {n} → Vec Bool n → Table n
monomial S = indicator S 1#

mono-mul : ∀ {n} (S T : Vec Bool n) → bmul (monomial S) (monomial T) ≐ monomial (zipWith _∨_ S T)
mono-mul [] [] [] = *-identityˡ 1#
mono-mul (false ∷ S) (false ∷ T) (false ∷ b) = mono-mul S T b
mono-mul (false ∷ S) (false ∷ T) (true ∷ b) =
  slot₁ (bmul-zeroʳ (monomial S) (λ _ → 0#) (λ _ → refl) b) (bmul-zeroˡ (λ _ → 0#) _ (λ _ → refl) b) (bmul-zeroˡ (λ _ → 0#) _ (λ _ → refl) b)
mono-mul (false ∷ S) (true ∷ T) (false ∷ b) = bmul-zeroʳ (monomial S) (λ _ → 0#) (λ _ → refl) b
mono-mul (false ∷ S) (true ∷ T) (true ∷ b) =
  slot₁ (mono-mul S T b) (bmul-zeroˡ (λ _ → 0#) (λ _ → 0#) (λ _ → refl) b) (bmul-zeroˡ (λ _ → 0#) _ (λ _ → refl) b)
mono-mul (true ∷ S) (false ∷ T) (false ∷ b) = bmul-zeroˡ (λ _ → 0#) _ (λ _ → refl) b
mono-mul (true ∷ S) (false ∷ T) (true ∷ b) =
  slot₂ (bmul-zeroˡ (λ _ → 0#) _ (λ _ → refl) b) (mono-mul S T b) (bmul-zeroʳ (monomial S) (λ _ → 0#) (λ _ → refl) b)
mono-mul (true ∷ S) (true ∷ T) (false ∷ b) = bmul-zeroˡ (λ _ → 0#) _ (λ _ → refl) b
mono-mul (true ∷ S) (true ∷ T) (true ∷ b) =
  slot₃ (bmul-zeroˡ (λ _ → 0#) _ (λ _ → refl) b) (bmul-zeroʳ (monomial S) (λ _ → 0#) (λ _ → refl) b) (mono-mul S T b)

-- xᵢ² = xᵢ: every monomial table is idempotent, because S ∪ S = S.
zipWith-∨-idem : ∀ {n} (S : Vec Bool n) → zipWith _∨_ S S ≡.≡ S
zipWith-∨-idem [] = ≡.refl
zipWith-∨-idem (false ∷ S) = ≡.cong (false ∷_) (zipWith-∨-idem S)
zipWith-∨-idem (true ∷ S) = ≡.cong (true ∷_) (zipWith-∨-idem S)

mono-idem : ∀ {n} (S : Vec Bool n) → bmul (monomial S) (monomial S) ≐ monomial S
mono-idem S b = trans (mono-mul S S b) (reflect (zipWith-∨-idem S))
  where reflect : ∀ {T} → T ≡.≡ S → monomial T b ≈ monomial S b
        reflect ≡.refl = refl
