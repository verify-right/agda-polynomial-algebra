{-# OPTIONS --safe --without-K #-}
-- Univariate polynomials over a commutative ring with setoid equality.
--
-- A polynomial is a list of coefficients, lowest degree first. Two lists are equal as polynomials (`_≈ₚ_`) when all
-- their coefficients are equal in R; trailing zeros are irrelevant. This is equality in R[X], not equality of
-- polynomial functions: over 𝔽_q, X^q and X have the same values but different coefficients.
--
-- Operations: sum `_+ₚ_`, scalar multiple `_·_`, negation `-ₚ_`, product `_*ₚ_` ((a + X·p)·q = a·q + X·(p·q)),
-- evaluation `eval`. Proved: congruence of every operation, the commutative ring laws up to `_≈ₚ_`, and that evaluation
-- is a ring homomorphism. The result `polyRing : CommutativeRing c ℓ` has the same levels as R, so it can be iterated
-- (`Polynomial.Multivariate`).
-- Sequences of coefficients and their sum are defined in `Polynomial.Coefficients`. For fixed q, p ↦ p·q is the additive
-- map with a ↦ a·q and X·p ↦ X·(p·q); evaluation at x is the additive map with a ↦ a and X·p ↦ x·p(x). Congruence,
-- distributivity, associativity, commutativity and multiplicativity of evaluation follow from the elimination and
-- uniqueness rules in `Polynomial.Elimination`. `Substitution` is the elimination rule of A[X] for algebras.
-- `Algebra.Polynomial.Base` is the instance at propositional equality. Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.ListRing {c ℓ} (R : CommutativeRing c ℓ) where

open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Algebra.Bundles using (CommutativeMonoid; Semiring)
open import Algebra.Morphism.Structures using (IsMonoidHomomorphism; IsSemiringHomomorphism)
import Algebra.Properties.CommutativeSemigroup as CommutativeSemigroup
open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; 1#; refl; sym; trans; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong; -‿cong to -ᴿ-cong)
private module R = CommutativeRing R
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Polynomial.Coefficients R.+-monoid public
open import Polynomial.Elimination R.+-monoid using (Computes; module Homomorphism; homomorphism; fusion; unique)

private
  A : Set c
  A = Carrier

  *ʳ : ∀ {a y y′} → y ≈ y′ → a * y ≈ a * y′
  *ʳ e = *ᴿ-cong refl e

------------------------------------------------------------------------
-- Operations.

infixl 7 _*ₚ_ _·_

_·_ : A → Poly → Poly
a · p = map (a *_) p

-ₚ_ : Poly → Poly
-ₚ p = map -_ p

_*ₚ_ : Poly → Poly → Poly
[] *ₚ q = []
(a ∷ p) *ₚ q = a · q +ₚ (0# ∷ p *ₚ q)

-- Constants and the variable.
const : A → Poly
const a = a ∷ []

X : Poly
X = 0# ∷ 1# ∷ []

-- Divisibility: d ∣ p when p ≈ₚ c·d for some c.
infix 4 _∣_
record _∣_ (d p : Poly) : Set (c ⊔ ℓ) where
  constructor divides
  field
    quotient : Poly
    equation : p ≈ₚ quotient *ₚ d

------------------------------------------------------------------------
-- Coefficients of the operations.

private
  0≈-0 : 0# ≈ - 0#
  0≈-0 = solve 0 (con (+ 0) := :- con (+ 0)) refl

coeff-· : ∀ a p n → coeff (a · p) n ≈ a * coeff p n
coeff-· a [] n = sym (zeroʳ a)
coeff-· a (b ∷ p) zero = refl
coeff-· a (b ∷ p) (suc n) = coeff-· a p n

coeff-neg : ∀ p n → coeff (-ₚ p) n ≈ - coeff p n
coeff-neg [] n = 0≈-0
coeff-neg (b ∷ p) zero = refl
coeff-neg (b ∷ p) (suc n) = coeff-neg p n

coeff-*-cons : ∀ a p q n → coeff ((a ∷ p) *ₚ q) n ≈ a * coeff q n + coeff (0# ∷ p *ₚ q) n
coeff-*-cons a p q n = trans (coeff-+ (a · q) (0# ∷ p *ₚ q) n) (+ᴿ-cong (coeff-· a q n) refl)

------------------------------------------------------------------------
-- Additive laws.

·-cong : ∀ {a b p q} → a ≈ b → p ≈ₚ q → a · p ≈ₚ b · q
·-cong {a} {b} {p} {q} e f = coeffs λ n →
  trans (coeff-· a p n) (trans (*ᴿ-cong e (at f n)) (sym (coeff-· b q n)))

neg-cong : ∀ {p q} → p ≈ₚ q → -ₚ p ≈ₚ -ₚ q
neg-cong {p} {q} e = coeffs λ n → trans (coeff-neg p n) (trans (-ᴿ-cong (at e n)) (sym (coeff-neg q n)))

+-comm : ∀ p q → p +ₚ q ≈ₚ q +ₚ p
+-comm p q = coeffs λ n → trans (coeff-+ p q n)
  (trans (R.+-comm _ _) (sym (coeff-+ q p n)))

-- Equality of polynomials is equality of differences with zero.
sub-zero : ∀ p q → p +ₚ (-ₚ q) ≈ₚ [] → p ≈ₚ q
sub-zero p q e = coeffs λ n → trans (solve 2 (λ x y → x := (x :+ (:- y)) :+ y) refl (coeff p n) (coeff q n))
  (trans (+ᴿ-cong (trans (+ᴿ-cong refl (sym (coeff-neg q n)))
    (trans (sym (coeff-+ p (-ₚ q) n)) (at e n))) refl)
    (+-identityˡ _))

sub-self : ∀ p → p +ₚ (-ₚ p) ≈ₚ []
sub-self p = coeffs λ n → trans (coeff-+ p (-ₚ p) n) (trans (+ᴿ-cong refl (coeff-neg p n))
  (solve 1 (λ x → x :+ (:- x) := con (+ 0)) refl (coeff p n)))

·-+ : ∀ a p q → a · (p +ₚ q) ≈ₚ a · p +ₚ a · q
·-+ a p q = coeffs λ n → trans (coeff-· a (p +ₚ q) n) (trans (*ʳ (coeff-+ p q n))
  (trans (R.distribˡ a _ _)
  (sym (trans (coeff-+ (a · p) (a · q) n) (+ᴿ-cong (coeff-· a p n) (coeff-· a q n))))))

·-· : ∀ a b p → a · (b · p) ≈ₚ (a * b) · p
·-· a b p = coeffs λ n → trans (coeff-· a (b · p) n) (trans (*ʳ (coeff-· b p n))
  (trans (sym (R.*-assoc a b _)) (sym (coeff-· (a * b) p n))))

-- Polynomials under addition.
private
  P+ : CommutativeMonoid c ℓ
  P+ = record { Carrier = Poly ; _≈_ = _≈ₚ_ ; _∙_ = _+ₚ_ ; ε = [] ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans } ; ∙-cong = +-cong }
        ; assoc = +-assoc }
      ; identity = (λ p → ≈-refl) , +-identityʳₚ }
    ; comm = +-comm } }
  module P+ = CommutativeMonoid P+
  open CommutativeSemigroup P+.commutativeSemigroup using (x∙yz≈y∙xz)

  Additive : (Poly → Poly) → Set _
  Additive = IsMonoidHomomorphism P+.rawMonoid P+.rawMonoid

  -- X·p, as a list.
  shift : Poly → Poly
  shift p = 0# ∷ p

  shift-cong : ∀ {p q} → p ≈ₚ q → shift p ≈ₚ shift q
  shift-cong = cons-cong refl

  shift-additive : Additive shift
  shift-additive = homomorphism shift-cong (λ p q → cons-cong (sym (+-identityʳ 0#)) ≈-refl) (≈-sym (split []))

  scale-additive : ∀ a → Additive (a ·_)
  scale-additive a = homomorphism (·-cong refl) (·-+ a) ≈-refl

  -- a ↦ a·q is additive.
  scalar-additive : ∀ q → IsMonoidHomomorphism R.+-rawMonoid P+.rawMonoid (_· q)
  scalar-additive q = homomorphism (λ e → ·-cong e ≈-refl)
    (λ a b → coeffs λ n → trans (coeff-· (a + b) q n) (trans (R.distribʳ _ a b)
      (sym (trans (coeff-+ (a · q) (b · q) n) (+ᴿ-cong (coeff-· a q n) (coeff-· b q n))))))
    (coeffs λ n → trans (coeff-· 0# q n) (zeroˡ _))

------------------------------------------------------------------------
-- Multiplicative laws.

private
  product : ∀ q → Computes P+ (_· q) shift (_*ₚ q)
  product q = record { on-[] = ≈-refl ; on-∷ = λ a p → ≈-refl }

  module Product q = Homomorphism P+ (scalar-additive q) shift-additive (product q)

-- Multiplying a zero polynomial gives zero.
zero-* : ∀ {p} q → p ≈ₚ [] → p *ₚ q ≈ₚ []
zero-* q = Product.vanishes q

*-congˡ : ∀ {p p′} q → p ≈ₚ p′ → p *ₚ q ≈ₚ p′ *ₚ q
*-congˡ q = Product.cong q

*-distribʳ : ∀ p p′ q → (p +ₚ p′) *ₚ q ≈ₚ p *ₚ q +ₚ p′ *ₚ q
*-distribʳ p p′ q = Product.+-homo q p p′

-- Shifting by X: (0 ∷ s) · r ≈ 0 ∷ s·r.
shift-* : ∀ s r → (0# ∷ s) *ₚ r ≈ₚ (0# ∷ s *ₚ r)
shift-* s r = +-cong (IsMonoidHomomorphism.ε-homo (scalar-additive r)) ≈-refl

·-* : ∀ a p q → (a · p) *ₚ q ≈ₚ a · (p *ₚ q)
·-* a p q = ≈-sym (fusion P+ P+ {h′ = λ p → (a · p) *ₚ q} (scale-additive a) shift-cong (λ b → ·-· a b q) (λ s → cons-cong (zeroʳ a) ≈-refl)
  (product q) (record { on-[] = ≈-refl ; on-∷ = λ b p → ≈-refl }) p)

*-assoc : ∀ p q r → (p *ₚ q) *ₚ r ≈ₚ p *ₚ (q *ₚ r)
*-assoc p q r = fusion P+ P+ (Product.isMonoidHomomorphism r) shift-cong (λ a → ·-* a q r) (λ s → shift-* s r)
  (product q) (product (q *ₚ r)) p

*-zeroʳ : ∀ q → q *ₚ [] ≈ₚ []
*-zeroʳ [] = ≈-refl
*-zeroʳ (a ∷ q) = ≈-trans (shift-cong (*-zeroʳ q)) (≈-sym (split []))

-- q · (a ∷ p) ≈ a·q + X·(q·p).
*-cons : ∀ q a p → q *ₚ (a ∷ p) ≈ₚ a · q +ₚ (0# ∷ q *ₚ p)
*-cons q a p = unique P+ shift-cong (product (a ∷ p)) (record
  { on-[] = ≈-sym (split [])
  ; on-∷ = λ b q → cons-cong (+ᴿ-cong (R.*-comm a b) refl) (x∙yz≈y∙xz (a · q) (b · p) (0# ∷ q *ₚ p)) }) q

*-comm : ∀ p q → p *ₚ q ≈ₚ q *ₚ p
*-comm p q = unique P+ shift-cong (product q) (record { on-[] = *-zeroʳ q ; on-∷ = *-cons q }) p

*-congʳ : ∀ p {q q′} → q ≈ₚ q′ → p *ₚ q ≈ₚ p *ₚ q′
*-congʳ p {q} {q′} e = ≈-trans (*-comm p q) (≈-trans (*-congˡ p e) (*-comm q′ p))

*-cong : ∀ {p p′ q q′} → p ≈ₚ p′ → q ≈ₚ q′ → p *ₚ q ≈ₚ p′ *ₚ q′
*-cong {p} {p′} {q} {q′} e f = ≈-trans (*-congˡ q e) (*-congʳ p′ f)

*-distribˡ : ∀ p q q′ → p *ₚ (q +ₚ q′) ≈ₚ p *ₚ q +ₚ p *ₚ q′
*-distribˡ p q q′ = ≈-trans (*-comm p (q +ₚ q′)) (≈-trans (*-distribʳ q q′ p) (+-cong (*-comm q p) (*-comm q′ p)))

-- Multiplication by a constant.
private
  const-* : ∀ a p → const a *ₚ p ≈ₚ a · p
  const-* a p = ≈-trans (+-cong (≈-refl {a · p}) (≈-sym (split []))) (+-identityʳₚ (a · p))

*-const : ∀ p a → p *ₚ const a ≈ₚ a · p
*-const p a = ≈-trans (*-comm p (const a)) (const-* a p)

-- Multiplication by a shifted polynomial on the right.
*-shift : ∀ p q → p *ₚ (0# ∷ q) ≈ₚ (0# ∷ p *ₚ q)
*-shift p q = ≈-trans (*-comm p (0# ∷ q)) (≈-trans (shift-* q p) (shift-cong (*-comm q p)))

*-identityˡ : ∀ p → const 1# *ₚ p ≈ₚ p
*-identityˡ p = ≈-trans (const-* 1# p) (coeffs λ n → trans (coeff-· 1# p n) (R.*-identityˡ _))

*-identityʳ : ∀ p → p *ₚ const 1# ≈ₚ p
*-identityʳ p = ≈-trans (*-comm p (const 1#)) (*-identityˡ p)

-- Scalars commute with products on either side.
*-· : ∀ p a q → p *ₚ (a · q) ≈ₚ a · (p *ₚ q)
*-· p a q = ≈-trans (*-comm p (a · q)) (≈-trans (·-* a q p) (·-cong refl (*-comm q p)))

-- Negation as multiplication by -1.
neg-· : ∀ p → -ₚ p ≈ₚ (- 1#) · p
neg-· p = coeffs λ n → trans (coeff-neg p n) (trans (solve 1 (λ x → :- x := (:- con (+ 1)) :* x) refl (coeff p n))
  (sym (coeff-· (- 1#) p n)))

*-neg : ∀ p q → p *ₚ (-ₚ q) ≈ₚ -ₚ (p *ₚ q)
*-neg p q = ≈-trans (*-congʳ p (neg-· q)) (≈-trans (*-· p (- 1#) q) (≈-sym (neg-· (p *ₚ q))))

-- Distributivity over differences.
*-sub : ∀ p q q′ → p *ₚ (q +ₚ (-ₚ q′)) ≈ₚ p *ₚ q +ₚ (-ₚ (p *ₚ q′))
*-sub p q q′ = ≈-trans (*-distribˡ p q (-ₚ q′)) (+-cong ≈-refl (*-neg p q′))

-- X·p = 0 ∷ p, and a ∷ p = const a + X·p.
X-shift : ∀ p → X *ₚ p ≈ₚ (0# ∷ p)
X-shift p = ≈-trans (*-comm X p) (≈-trans (*-shift p (1# ∷ [])) (cons-cong refl (*-identityʳ p)))

cons-decompose : ∀ a p → (a ∷ p) ≈ₚ const a +ₚ X *ₚ p
cons-decompose a p = ≈-trans (cons-cong (sym (+-identityʳ a)) (≈-refl {p})) (≈-sym (+-cong {const a} {const a} ≈-refl (X-shift p)))

------------------------------------------------------------------------
-- A[X] as a commutative ring with equality ≈ₚ.

-ₚ-inverseʳ : ∀ p → p +ₚ (-ₚ p) ≈ₚ []
-ₚ-inverseʳ = sub-self

-ₚ-inverseˡ : ∀ p → (-ₚ p) +ₚ p ≈ₚ []
-ₚ-inverseˡ p = ≈-trans (+-comm (-ₚ p) p) (sub-self p)

polyRing : CommutativeRing _ _
polyRing = record
  { Carrier = Poly ; _≈_ = _≈ₚ_ ; _+_ = _+ₚ_ ; _*_ = _*ₚ_ ; -_ = -ₚ_ ; 0# = [] ; 1# = const 1#
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans }
                ; ∙-cong = +-cong }
              ; assoc = +-assoc }
            ; identity = (λ p → ≈-refl) , +-identityʳₚ }
          ; inverse = -ₚ-inverseˡ , -ₚ-inverseʳ
          ; ⁻¹-cong = neg-cong }
        ; comm = +-comm }
      ; *-cong = *-cong
      ; *-assoc = *-assoc
      ; *-identity = *-identityˡ , *-identityʳ
      ; distrib = *-distribˡ , (λ x y z → *-distribʳ y z x) }
    ; *-comm = *-comm } }

------------------------------------------------------------------------
-- The elimination rule of A[X] for algebras.
--
-- Let φ : A → S be a homomorphism of semirings and x an element of S commuting with every φ a. A map h with
--     h 0 = 0   and   h (a + X·p) = φ a + x · h p
-- is a homomorphism of semirings A[X] → S with h a = φ a and h X = x. S need not be commutative.

module Substitution {s ℓs} (S : Semiring s ℓs) {φ : A → Semiring.Carrier S}
  (hom : IsSemiringHomomorphism (Semiring.rawSemiring R.semiring) (Semiring.rawSemiring S) φ)
  (x : Semiring.Carrier S) (commutes : ∀ a → Semiring._≈_ S (Semiring._*_ S (φ a) x) (Semiring._*_ S x (φ a)))
  {h : Poly → Semiring.Carrier S} (H : Computes (Semiring.+-commutativeMonoid S) φ (Semiring._*_ S x) h) where
  private
    module S = Semiring S
    module φ = IsSemiringHomomorphism hom
    open Computes H

    times-additive : ∀ y → IsMonoidHomomorphism S.+-rawMonoid S.+-rawMonoid (y S.*_)
    times-additive y = homomorphism S.*-congˡ (S.distribˡ y) (S.zeroʳ y)

  open Homomorphism S.+-commutativeMonoid φ.+-isMonoidHomomorphism (times-additive x) H public

  const-homo : ∀ a → h (const a) S.≈ φ a
  const-homo a = S.trans (on-∷ a []) (S.trans (S.+-congˡ (S.trans (S.*-congˡ on-[]) (S.zeroʳ x))) (S.+-identityʳ (φ a)))

  X-homo : h X S.≈ x
  X-homo = S.trans (on-∷ 0# (1# ∷ [])) (S.trans (S.+-cong φ.0#-homo (S.*-congˡ (S.trans (const-homo 1#) φ.1#-homo)))
    (S.trans (S.+-identityˡ _) (S.*-identityʳ x)))

  ·-homo : ∀ a p → h (a · p) S.≈ φ a S.* h p
  ·-homo a p = S.sym (fusion S.+-commutativeMonoid S.+-commutativeMonoid {h′ = λ p → h (a · p)} (times-additive (φ a))
    S.*-congˡ (λ b → S.sym (φ.*-homo a b))
    (λ y → S.trans (S.sym (S.*-assoc (φ a) x y)) (S.trans (S.*-congʳ (commutes a)) (S.*-assoc x (φ a) y)))
    H (record { on-[] = on-[] ; on-∷ = λ b p → on-∷ (a * b) (a · p) }) p)

  *-homo : ∀ p q → h (p *ₚ q) S.≈ h p S.* h q
  *-homo p q = fusion P+ S.+-commutativeMonoid {h′ = λ p → h p S.* h q} isMonoidHomomorphism S.*-congˡ (λ a → ·-homo a q)
    (λ s → S.trans (on-∷ 0# s) (S.trans (S.+-congʳ φ.0#-homo) (S.+-identityˡ _))) (product q)
    (record { on-[] = S.trans (S.*-congʳ on-[]) (S.zeroˡ (h q)) ; on-∷ = λ a p → S.trans (S.*-congʳ (on-∷ a p))
      (S.trans (S.distribʳ (h q) (φ a) (x S.* h p)) (S.+-congˡ (S.*-assoc x (h p) (h q)))) }) p

------------------------------------------------------------------------
-- Evaluation is a ring homomorphism.

eval : Poly → A → A
eval [] x = 0#
eval (a ∷ p) x = a + x * eval p x

private
  module Evaluation x = Substitution R.semiring {φ = λ a → a}
    (record { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = homomorphism (λ e → e) (λ a b → refl) refl ; *-homo = λ a b → refl } ; 1#-homo = refl })
    x (λ a → R.*-comm a x) {h = λ p → eval p x} (record { on-[] = refl ; on-∷ = λ a p → refl })

eval-zero : ∀ {p} x → p ≈ₚ [] → eval p x ≈ 0#
eval-zero x = Evaluation.vanishes x

eval-cong : ∀ {p q} x → p ≈ₚ q → eval p x ≈ eval q x
eval-cong x = Evaluation.cong x

eval-+ : ∀ p q x → eval (p +ₚ q) x ≈ eval p x + eval q x
eval-+ p q x = Evaluation.+-homo x p q

eval-· : ∀ a p x → eval (a · p) x ≈ a * eval p x
eval-· a p x = Evaluation.·-homo x a p

eval-neg : ∀ p x → eval (-ₚ p) x ≈ - eval p x
eval-neg p x = trans (eval-cong x (neg-· p)) (trans (eval-· (- 1#) p x)
  (solve 1 (λ u → (:- con (+ 1)) :* u := :- u) refl (eval p x)))

eval-* : ∀ p q x → eval (p *ₚ q) x ≈ eval p x * eval q x
eval-* p q x = Evaluation.*-homo x p q

eval-const : ∀ a x → eval (const a) x ≈ a
eval-const a x = Evaluation.const-homo x a
