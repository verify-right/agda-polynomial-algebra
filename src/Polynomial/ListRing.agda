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
-- This is the setoid-equality version of agda-math `Algebra.Polynomial.Base`, which assumes propositional equality on R
-- and therefore cannot be iterated. Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.ListRing {c ℓ} (R : CommutativeRing c ℓ) where

open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Integer.Base using (+_)
open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; 1#; refl; sym; trans; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong; -‿cong to -ᴿ-cong)
private module R = CommutativeRing R
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)

private
  A : Set c
  A = Carrier


-- First-order congruence helpers (the ring has no `cong` for arbitrary functions).
private
  +ˡ : ∀ {x x′ z} → x ≈ x′ → x + z ≈ x′ + z
  +ˡ e = +ᴿ-cong e refl
  +ʳ : ∀ {a y y′} → y ≈ y′ → a + y ≈ a + y′
  +ʳ e = +ᴿ-cong refl e
  *ʳ : ∀ {a y y′} → y ≈ y′ → a * y ≈ a * y′
  *ʳ e = *ᴿ-cong refl e
  hA : ∀ {x x′ c} → x ≈ x′ → x * c + 0# ≈ x′ * c + 0#
  hA e = +ˡ (*ᴿ-cong e refl)
  hB : ∀ {x x′ y y′ c} → x ≈ x′ → y ≈ y′ → x * c + y ≈ x′ * c + y′
  hB e f = +ᴿ-cong (*ᴿ-cong e refl) f
  hC : ∀ {a x x′} → x ≈ x′ → a * x + 0# ≈ a * x′ + 0#
  hC e = +ˡ (*ʳ e)
  hD : ∀ {a x x′ y y′} → x ≈ x′ → y ≈ y′ → a * x + y ≈ a * x′ + y′
  hD e f = +ᴿ-cong (*ʳ e) f
  hE : ∀ {x u u′ v v′} → u ≈ u′ → v ≈ v′ → u + x * v ≈ u′ + x * v′
  hE e f = +ᴿ-cong e (*ʳ f)
  hF : ∀ {a x v v′} → v ≈ v′ → a + x * v ≈ a + x * v′
  hF e = +ʳ (*ʳ e)
  hG : ∀ {x u u′ v v′} → u ≈ u′ → v ≈ v′ → u + (0# + x * v) ≈ u′ + (0# + x * v′)
  hG e f = +ᴿ-cong e (+ʳ (*ʳ f))

Poly : Set c
Poly = List A

------------------------------------------------------------------------
-- Coefficients and equality.

coeff : Poly → ℕ → A
coeff [] n = 0#
coeff (a ∷ p) zero = a
coeff (a ∷ p) (suc n) = coeff p n

infix 4 _≈ₚ_
record _≈ₚ_ (p q : Poly) : Set ℓ where
  constructor coeffs
  field at : ∀ n → coeff p n ≈ coeff q n
open _≈ₚ_ public

≈-refl : ∀ {p} → p ≈ₚ p
≈-refl = coeffs λ n → refl

≈-sym : ∀ {p q} → p ≈ₚ q → q ≈ₚ p
≈-sym e = coeffs λ n → sym (at e n)

≈-trans : ∀ {p q r} → p ≈ₚ q → q ≈ₚ r → p ≈ₚ r
≈-trans e f = coeffs λ n → trans (at e n) (at f n)

-- A list is determined up to ≈ₚ by its head and tail coefficients.
hd : Poly → A
hd p = coeff p zero

tl : Poly → Poly
tl [] = []
tl (a ∷ p) = p

coeff-tl : ∀ p n → coeff (tl p) n ≈ coeff p (suc n)
coeff-tl [] n = refl
coeff-tl (a ∷ p) n = refl

cons-cong : ∀ {a b p q} → a ≈ b → p ≈ₚ q → (a ∷ p) ≈ₚ (b ∷ q)
cons-cong {a} {b} {p} {q} e f = coeffs go
  where
  go : ∀ n → coeff (a ∷ p) n ≈ coeff (b ∷ q) n
  go zero = e
  go (suc n) = at f n

-- Head and tail of an equality.
≈-head : ∀ {a b p q} → (a ∷ p) ≈ₚ (b ∷ q) → a ≈ b
≈-head e = at e zero

≈-tail : ∀ {a b p q} → (a ∷ p) ≈ₚ (b ∷ q) → p ≈ₚ q
≈-tail e = coeffs λ n → at e (suc n)

-- p ≈ₚ hd p ∷ tl p.
split : ∀ p → p ≈ₚ (hd p ∷ tl p)
split [] = coeffs go
  where
  go : ∀ n → coeff [] n ≈ coeff (0# ∷ []) n
  go zero = refl
  go (suc n) = refl
split (a ∷ p) = ≈-refl

------------------------------------------------------------------------
-- Operations.

infixl 6 _+ₚ_
infixl 7 _*ₚ_ _·_

_+ₚ_ : Poly → Poly → Poly
[] +ₚ q = q
(a ∷ p) +ₚ [] = a ∷ p
(a ∷ p) +ₚ (b ∷ q) = (a + b) ∷ (p +ₚ q)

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

coeff-+ : ∀ p q n → coeff (p +ₚ q) n ≈ coeff p n + coeff q n
coeff-+ [] q n = sym (+-identityˡ _)
coeff-+ (a ∷ p) [] n = sym (+-identityʳ _)
coeff-+ (a ∷ p) (b ∷ q) zero = refl
coeff-+ (a ∷ p) (b ∷ q) (suc n) = coeff-+ p q n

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
-- Congruence.

+-cong : ∀ {p p′ q q′} → p ≈ₚ p′ → q ≈ₚ q′ → p +ₚ q ≈ₚ p′ +ₚ q′
+-cong {p} {p′} {q} {q′} e f = coeffs λ n →
  trans (coeff-+ p q n) (trans (+ᴿ-cong (at e n) (at f n)) (sym (coeff-+ p′ q′ n)))

·-cong : ∀ {a b p q} → a ≈ b → p ≈ₚ q → a · p ≈ₚ b · q
·-cong {a} {b} {p} {q} e f = coeffs λ n →
  trans (coeff-· a p n) (trans (*ᴿ-cong e (at f n)) (sym (coeff-· b q n)))

neg-cong : ∀ {p q} → p ≈ₚ q → -ₚ p ≈ₚ -ₚ q
neg-cong {p} {q} e = coeffs λ n → trans (coeff-neg p n) (trans (-ᴿ-cong (at e n)) (sym (coeff-neg q n)))

-- Multiplying a zero polynomial gives zero.
zero-* : ∀ {p} q → p ≈ₚ [] → p *ₚ q ≈ₚ []
zero-* {[]} q e = ≈-refl
zero-* {a ∷ p} q e = coeffs λ n → trans (coeff-*-cons a p q n) (go n)
  where
  rest : p *ₚ q ≈ₚ []
  rest = zero-* {p} q (coeffs λ m → at e (suc m))
  go : ∀ n → a * coeff q n + coeff (0# ∷ p *ₚ q) n ≈ 0#
  go zero = trans (hA (at e zero))
    (solve 1 (λ y → con (+ 0) :* y :+ con (+ 0) := con (+ 0)) refl (coeff q zero))
  go (suc n) = trans (hB (at e zero) (at rest n))
    (solve 1 (λ y → con (+ 0) :* y :+ con (+ 0) := con (+ 0)) refl (coeff q (suc n)))

*-congʳ : ∀ p {q q′} → q ≈ₚ q′ → p *ₚ q ≈ₚ p *ₚ q′
*-congʳ [] f = ≈-refl
*-congʳ (a ∷ p) f = +-cong (·-cong refl f) (cons-cong refl (*-congʳ p f))

*-congˡ : ∀ {p p′} q → p ≈ₚ p′ → p *ₚ q ≈ₚ p′ *ₚ q
*-congˡ {[]} {p′} q e = ≈-sym (zero-* q (≈-sym e))
*-congˡ {a ∷ p} {p′} q e = ≈-trans step (≈-sym (split-* p′))
  where
  step : (a ∷ p) *ₚ q ≈ₚ (hd p′ ∷ tl p′) *ₚ q
  step = +-cong (·-cong (at e zero) ≈-refl)
    (cons-cong refl (*-congˡ {p} {tl p′} q (coeffs λ n → trans (at e (suc n)) (sym (coeff-tl p′ n)))))
  split-* : ∀ r → r *ₚ q ≈ₚ (hd r ∷ tl r) *ₚ q
  split-* [] = ≈-sym (zero-* q (≈-sym (split [])))
  split-* (b ∷ r) = ≈-refl

*-cong : ∀ {p p′ q q′} → p ≈ₚ p′ → q ≈ₚ q′ → p *ₚ q ≈ₚ p′ *ₚ q′
*-cong {p} {p′} {q} {q′} e f = ≈-trans (*-congˡ q e) (*-congʳ p′ f)

------------------------------------------------------------------------
-- Additive laws.

+-comm : ∀ p q → p +ₚ q ≈ₚ q +ₚ p
+-comm p q = coeffs λ n → trans (coeff-+ p q n)
  (trans (R.+-comm _ _) (sym (coeff-+ q p n)))

+-assoc : ∀ p q r → (p +ₚ q) +ₚ r ≈ₚ p +ₚ (q +ₚ r)
+-assoc p q r = coeffs λ n → trans (coeff-+ (p +ₚ q) r n) (trans (+ᴿ-cong (coeff-+ p q n) refl)
  (trans (R.+-assoc _ _ _)
  (trans (+ᴿ-cong refl (sym (coeff-+ q r n))) (sym (coeff-+ p (q +ₚ r) n)))))

+-identityʳₚ : ∀ p → p +ₚ [] ≈ₚ p
+-identityʳₚ p = coeffs λ n → trans (coeff-+ p [] n) (+-identityʳ _)

-- Equality of polynomials is equality of differences with zero.
sub-zero : ∀ p q → p +ₚ (-ₚ q) ≈ₚ [] → p ≈ₚ q
sub-zero p q e = coeffs λ n → trans (solve 2 (λ x y → x := (x :+ (:- y)) :+ y) refl (coeff p n) (coeff q n))
  (trans (+ˡ (trans (+ʳ (sym (coeff-neg q n)))
    (trans (sym (coeff-+ p (-ₚ q) n)) (at e n))))
    (+-identityˡ _))

sub-self : ∀ p → p +ₚ (-ₚ p) ≈ₚ []
sub-self p = coeffs λ n → trans (coeff-+ p (-ₚ p) n) (trans (+ʳ (coeff-neg p n))
  (solve 1 (λ x → x :+ (:- x) := con (+ 0)) refl (coeff p n)))

------------------------------------------------------------------------
-- Multiplicative laws.

-- Shifting by X: (0 ∷ s) · r ≈ 0 ∷ s·r.
shift-* : ∀ s r → (0# ∷ s) *ₚ r ≈ₚ (0# ∷ s *ₚ r)
shift-* s r = coeffs λ n → trans (coeff-*-cons 0# s r n)
  (trans (+ᴿ-cong (zeroˡ (coeff r n)) refl) (+-identityˡ _))

·-* : ∀ a p q → (a · p) *ₚ q ≈ₚ a · (p *ₚ q)
·-* a [] q = ≈-refl
·-* a (b ∷ p) q = coeffs λ n → trans (coeff-*-cons (a * b) (a · p) q n) (trans (go n)
  (sym (coeff-· a ((b ∷ p) *ₚ q) n)))
  where
  go : ∀ n → (a * b) * coeff q n + coeff (0# ∷ (a · p) *ₚ q) n ≈ a * coeff ((b ∷ p) *ₚ q) n
  go zero = trans (solve 3 (λ a b y → (a :* b) :* y :+ con (+ 0) := a :* (b :* y :+ con (+ 0))) refl a b (coeff q zero))
    (*ʳ (sym (coeff-*-cons b p q zero)))
  go (suc n) = trans (+ᴿ-cong refl (trans (at (·-* a p q) n) (coeff-· a (p *ₚ q) n)))
    (trans (solve 4 (λ a b y z → (a :* b) :* y :+ a :* z := a :* (b :* y :+ z)) refl a b (coeff q (suc n)) (coeff (p *ₚ q) n))
    (*ʳ (sym (coeff-*-cons b p q (suc n)))))

*-distribʳ : ∀ p p′ q → (p +ₚ p′) *ₚ q ≈ₚ p *ₚ q +ₚ p′ *ₚ q
*-distribʳ [] p′ q = ≈-refl
*-distribʳ (a ∷ p) [] q = ≈-sym (+-identityʳₚ ((a ∷ p) *ₚ q))
*-distribʳ (a ∷ p) (b ∷ p′) q = coeffs λ n →
  trans (coeff-*-cons (a + b) (p +ₚ p′) q n) (trans (go n) (sym (coeff-+ ((a ∷ p) *ₚ q) ((b ∷ p′) *ₚ q) n)))
  where
  go : ∀ n → (a + b) * coeff q n + coeff (0# ∷ (p +ₚ p′) *ₚ q) n
           ≈ coeff ((a ∷ p) *ₚ q) n + coeff ((b ∷ p′) *ₚ q) n
  go zero = trans (solve 3 (λ a b y → (a :+ b) :* y :+ con (+ 0) := (a :* y :+ con (+ 0)) :+ (b :* y :+ con (+ 0))) refl a b (coeff q zero))
    (sym (+ᴿ-cong (coeff-*-cons a p q zero) (coeff-*-cons b p′ q zero)))
  go (suc n) = trans (+ᴿ-cong refl (trans (at (*-distribʳ p p′ q) n) (coeff-+ (p *ₚ q) (p′ *ₚ q) n)))
    (trans (solve 5 (λ a b y u v → (a :+ b) :* y :+ (u :+ v) := (a :* y :+ u) :+ (b :* y :+ v)) refl a b (coeff q (suc n)) (coeff (p *ₚ q) n) (coeff (p′ *ₚ q) n))
    (sym (+ᴿ-cong (coeff-*-cons a p q (suc n)) (coeff-*-cons b p′ q (suc n)))))

*-distribˡ : ∀ p q q′ → p *ₚ (q +ₚ q′) ≈ₚ p *ₚ q +ₚ p *ₚ q′
*-distribˡ [] q q′ = ≈-refl
*-distribˡ (a ∷ p) q q′ = coeffs λ n →
  trans (coeff-*-cons a p (q +ₚ q′) n) (trans (go n) (sym (coeff-+ ((a ∷ p) *ₚ q) ((a ∷ p) *ₚ q′) n)))
  where
  go : ∀ n → a * coeff (q +ₚ q′) n + coeff (0# ∷ p *ₚ (q +ₚ q′)) n
           ≈ coeff ((a ∷ p) *ₚ q) n + coeff ((a ∷ p) *ₚ q′) n
  go zero = trans (hC (coeff-+ q q′ zero))
    (trans (solve 3 (λ a y z → a :* (y :+ z) :+ con (+ 0) := (a :* y :+ con (+ 0)) :+ (a :* z :+ con (+ 0))) refl a (coeff q zero) (coeff q′ zero))
    (sym (+ᴿ-cong (coeff-*-cons a p q zero) (coeff-*-cons a p q′ zero))))
  go (suc n) = trans (hD (coeff-+ q q′ (suc n)) (trans (at (*-distribˡ p q q′) n) (coeff-+ (p *ₚ q) (p *ₚ q′) n)))
    (trans (solve 5 (λ a y z u v → a :* (y :+ z) :+ (u :+ v) := (a :* y :+ u) :+ (a :* z :+ v)) refl a (coeff q (suc n)) (coeff q′ (suc n)) (coeff (p *ₚ q) n) (coeff (p *ₚ q′) n))
    (sym (+ᴿ-cong (coeff-*-cons a p q (suc n)) (coeff-*-cons a p q′ (suc n)))))

*-assoc : ∀ p q r → (p *ₚ q) *ₚ r ≈ₚ p *ₚ (q *ₚ r)
*-assoc [] q r = ≈-refl
*-assoc (a ∷ p) q r =
  ≈-trans (*-distribʳ (a · q) (0# ∷ p *ₚ q) r)
  (+-cong (·-* a q r) (≈-trans (shift-* (p *ₚ q) r) (cons-cong refl (*-assoc p q r))))

-- Multiplication by a constant on the right.
*-const : ∀ p a → p *ₚ const a ≈ₚ a · p
*-const [] a = ≈-refl
*-const (b ∷ p) a = coeffs λ n → trans (coeff-*-cons b p (const a) n) (go n)
  where
  go : ∀ n → b * coeff (const a) n + coeff (0# ∷ p *ₚ const a) n ≈ coeff (a · (b ∷ p)) n
  go zero = solve 2 (λ a b → b :* a :+ con (+ 0) := a :* b) refl a b
  go (suc n) = trans (+ᴿ-cong (zeroʳ b) (trans (at (*-const p a) n) (coeff-· a p n)))
    (trans (+-identityˡ _) (sym (coeff-· a p n)))

-- Multiplication by a shifted polynomial on the right.
*-shift : ∀ p q → p *ₚ (0# ∷ q) ≈ₚ (0# ∷ p *ₚ q)
*-shift [] q = split []
*-shift (a ∷ p) q = coeffs λ n → trans (coeff-*-cons a p (0# ∷ q) n) (go n)
  where
  go : ∀ n → a * coeff (0# ∷ q) n + coeff (0# ∷ p *ₚ (0# ∷ q)) n ≈ coeff (0# ∷ (a ∷ p) *ₚ q) n
  go zero = trans (+ᴿ-cong (zeroʳ a) refl) (+-identityʳ 0#)
  go (suc n) = trans (+ᴿ-cong refl (at (*-shift p q) n)) (sym (coeff-*-cons a p q n))

-- q · (a ∷ p) ≈ a·q + X·(q·p).
*-cons : ∀ q a p → q *ₚ (a ∷ p) ≈ₚ a · q +ₚ (0# ∷ q *ₚ p)
*-cons q a p = ≈-trans (*-congʳ q decompose)
  (≈-trans (*-distribˡ q (const a) (0# ∷ p)) (+-cong (*-const q a) (*-shift q p)))
  where
  decompose : (a ∷ p) ≈ₚ const a +ₚ (0# ∷ p)
  decompose = cons-cong (sym (+-identityʳ a)) ≈-refl

*-zeroʳ : ∀ q → q *ₚ [] ≈ₚ []
*-zeroʳ [] = ≈-refl
*-zeroʳ (a ∷ q) = coeffs λ n → trans (coeff-*-cons a q [] n) (go n)
  where
  go : ∀ n → a * 0# + coeff (0# ∷ q *ₚ []) n ≈ 0#
  go zero = trans (+ᴿ-cong (zeroʳ a) refl) (+-identityʳ 0#)
  go (suc n) = trans (+ᴿ-cong (zeroʳ a) (at (*-zeroʳ q) n)) (+-identityʳ 0#)

*-comm : ∀ p q → p *ₚ q ≈ₚ q *ₚ p
*-comm [] q = ≈-sym (*-zeroʳ q)
*-comm (a ∷ p) q = ≈-sym (≈-trans (*-cons q a p) (+-cong ≈-refl (cons-cong refl (*-comm q p))))

*-identityˡ : ∀ p → const 1# *ₚ p ≈ₚ p
*-identityˡ p = coeffs λ n → trans (coeff-*-cons 1# [] p n) (go n)
  where
  go : ∀ n → 1# * coeff p n + coeff (0# ∷ [] *ₚ p) n ≈ coeff p n
  go zero = trans (+-identityʳ _) (R.*-identityˡ _)
  go (suc n) = trans (+-identityʳ _) (R.*-identityˡ _)

*-identityʳ : ∀ p → p *ₚ const 1# ≈ₚ p
*-identityʳ p = ≈-trans (*-comm p (const 1#)) (*-identityˡ p)

-- Scalars commute with products on either side.
*-· : ∀ p a q → p *ₚ (a · q) ≈ₚ a · (p *ₚ q)
*-· p a q = ≈-trans (*-comm p (a · q)) (≈-trans (·-* a q p) (·-cong refl (*-comm q p)))

·-+ : ∀ a p q → a · (p +ₚ q) ≈ₚ a · p +ₚ a · q
·-+ a p q = coeffs λ n → trans (coeff-· a (p +ₚ q) n) (trans (*ʳ (coeff-+ p q n))
  (trans (R.distribˡ a _ _)
  (sym (trans (coeff-+ (a · p) (a · q) n) (+ᴿ-cong (coeff-· a p n) (coeff-· a q n))))))

·-· : ∀ a b p → a · (b · p) ≈ₚ (a * b) · p
·-· a b p = coeffs λ n → trans (coeff-· a (b · p) n) (trans (*ʳ (coeff-· b p n))
  (trans (sym (R.*-assoc a b _)) (sym (coeff-· (a * b) p n))))

-- Negation as multiplication by -1.
neg-· : ∀ p → -ₚ p ≈ₚ (- 1#) · p
neg-· p = coeffs λ n → trans (coeff-neg p n) (trans (solve 1 (λ x → :- x := (:- con (+ 1)) :* x) refl (coeff p n))
  (sym (coeff-· (- 1#) p n)))

*-neg : ∀ p q → p *ₚ (-ₚ q) ≈ₚ -ₚ (p *ₚ q)
*-neg p q = ≈-trans (*-congʳ p (neg-· q)) (≈-trans (*-· p (- 1#) q) (≈-sym (neg-· (p *ₚ q))))

-- Distributivity over differences.
*-sub : ∀ p q q′ → p *ₚ (q +ₚ (-ₚ q′)) ≈ₚ p *ₚ q +ₚ (-ₚ (p *ₚ q′))
*-sub p q q′ = ≈-trans (*-distribˡ p q (-ₚ q′)) (+-cong ≈-refl (*-neg p q′))

------------------------------------------------------------------------
-- Evaluation is a ring homomorphism.

eval : Poly → A → A
eval [] x = 0#
eval (a ∷ p) x = a + x * eval p x

eval-zero : ∀ {p} x → p ≈ₚ [] → eval p x ≈ 0#
eval-zero {[]} x e = refl
eval-zero {a ∷ p} x e = trans (hE (at e zero) (eval-zero {p} x (coeffs λ n → at e (suc n))))
  (trans (+ʳ (zeroʳ x)) (+-identityˡ 0#))

eval-cong : ∀ {p q} x → p ≈ₚ q → eval p x ≈ eval q x
eval-cong {[]} {q} x e = sym (eval-zero x (≈-sym e))
eval-cong {a ∷ p} {[]} x e = eval-zero x e
eval-cong {a ∷ p} {b ∷ q} x e = hE (≈-head e) (eval-cong x (≈-tail e))

eval-+ : ∀ p q x → eval (p +ₚ q) x ≈ eval p x + eval q x
eval-+ [] q x = sym (+-identityˡ _)
eval-+ (a ∷ p) [] x = sym (+-identityʳ _)
eval-+ (a ∷ p) (b ∷ q) x = trans (hF (eval-+ p q x))
  (solve 5 (λ a b x u v → (a :+ b) :+ x :* (u :+ v) := (a :+ x :* u) :+ (b :+ x :* v)) refl a b x (eval p x) (eval q x))

eval-· : ∀ a p x → eval (a · p) x ≈ a * eval p x
eval-· a [] x = sym (zeroʳ a)
eval-· a (b ∷ p) x = trans (hF (eval-· a p x))
  (solve 4 (λ a b x u → a :* b :+ x :* (a :* u) := a :* (b :+ x :* u)) refl a b x (eval p x))

eval-neg : ∀ p x → eval (-ₚ p) x ≈ - eval p x
eval-neg p x = trans (eval-cong x (neg-· p)) (trans (eval-· (- 1#) p x)
  (solve 1 (λ u → (:- con (+ 1)) :* u := :- u) refl (eval p x)))

eval-* : ∀ p q x → eval (p *ₚ q) x ≈ eval p x * eval q x
eval-* [] q x = sym (zeroˡ _)
eval-* (a ∷ p) q x = trans (eval-+ (a · q) (0# ∷ p *ₚ q) x)
  (trans (hG (eval-· a q x) (eval-* p q x))
  (solve 4 (λ a x u v → a :* v :+ (con (+ 0) :+ x :* (u :* v)) := (a :+ x :* u) :* v) refl a x (eval p x) (eval q x)))

eval-const : ∀ a x → eval (const a) x ≈ a
eval-const a x = trans (+ʳ (zeroʳ x)) (+-identityʳ a)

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
  where open import Data.Product.Base using (_,_)
