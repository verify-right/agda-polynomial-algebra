------------------------------------------------------------------------
-- Quadratic orders R[ω] with ω² = t ω − n
--
-- Elements a + b ω, multiplied using ω² = t ω − n.  The conjugate of ω
-- is t − ω (the other root of X² − t X + n), so
--
--   conj (a + b ω) = (a + t b) − b ω,
--   norm (a + b ω) = a² + t a b + n b²  = (a + b ω)(a + b ω̄).
--
--   * conj-norm : x · conj x = norm x;
--   * norm-*    : norm (x y) = norm x · norm y;
--   * trace-+, cayley-hamilton : the trace 2a + t b is additive and
--     x² − Tr(x) x + N(x) = 0.
--
-- Special cases: R[√d] (t = 0, n = −d; Ring.QuadraticExtension, which
-- predates this module) and the Eisenstein integers ℤ[ω], ω² = −ω − 1
-- (t = −1, n = 1, norm a² − a b + b²).
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 1, §4 (ℤ[ω]) and Chapter 9, §1.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Ring.QuadraticOrder {c ℓ} (R : CommutativeRing c ℓ)
  (t n : CommutativeRing.Carrier R) where

open CommutativeRing R
open import Data.Product.Base using (_×_; _,_)
open import Data.Integer.Base using (+_)
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

infix 5 _+ω_
record Q : Set c where
  constructor _+ω_
  field re im : Carrier
open Q public

infix 4 _≋_
_≋_ : Q → Q → Set ℓ
x ≋ y = (re x ≈ re y) × (im x ≈ im y)

infixl 7 _⊗_
_⊗_ : Q → Q → Q
(a +ω b) ⊗ (a′ +ω b′) = (a * a′ - n * (b * b′)) +ω (a * b′ + b * a′ + t * (b * b′))

conj : Q → Q
conj (a +ω b) = (a + t * b) +ω (- b)

norm : Q → Carrier
norm (a +ω b) = a * a + t * (a * b) + n * (b * b)

conj-norm : ∀ x → (x ⊗ conj x) ≋ (norm x +ω 0#)
conj-norm (a +ω b) =
  solve 4 (λ T N a b → a :* (a :+ T :* b) :- N :* (b :* (:- b))
                     := a :* a :+ T :* (a :* b) :+ N :* (b :* b)) refl t n a b ,
  solve 4 (λ T N a b → a :* (:- b) :+ b :* (a :+ T :* b) :+ T :* (b :* (:- b))
                     := con (+ 0)) refl t n a b

norm-* : ∀ x y → norm (x ⊗ y) ≈ norm x * norm y
norm-* (a +ω b) (a′ +ω b′) = solve 6 (λ T N a b a′ b′ →
    let u = a :* a′ :- N :* (b :* b′)
        v = a :* b′ :+ b :* a′ :+ T :* (b :* b′)
    in u :* u :+ T :* (u :* v) :+ N :* (v :* v)
       := (a :* a :+ T :* (a :* b) :+ N :* (b :* b))
          :* (a′ :* a′ :+ T :* (a′ :* b′) :+ N :* (b′ :* b′)))
  refl t n a b a′ b′

------------------------------------------------------------------------
-- Trace and the characteristic polynomial
--
-- Tr (a + b ω) = (a + b ω) + conj (a + b ω) = 2a + t b.  Every element
-- is a root of X² − Tr(x) X + N(x) (`cayley-hamilton`), and the trace is
-- additive (`trace-+`).

infixl 6 _⊕_
_⊕_ : Q → Q → Q
(a +ω b) ⊕ (a′ +ω b′) = (a + a′) +ω (b + b′)

trace : Q → Carrier
trace (a +ω b) = a + a + t * b

trace-+ : ∀ x y → trace (x ⊕ y) ≈ trace x + trace y
trace-+ (a +ω b) (a′ +ω b′) = solve 5 (λ T a b a′ b′ →
  (a :+ a′) :+ (a :+ a′) :+ T :* (b :+ b′) := (a :+ a :+ T :* b) :+ (a′ :+ a′ :+ T :* b′))
  refl t a b a′ b′

scalar : Carrier → Q → Q
scalar k (a +ω b) = (k * a) +ω (k * b)

-- x² − Tr(x)·x + N(x) = 0, componentwise.
cayley-hamilton : ∀ x →
  ((x ⊗ x) ⊕ scalar (- trace x) x ⊕ (norm x +ω 0#)) ≋ (0# +ω 0#)
cayley-hamilton (a +ω b) =
  solve 4 (λ T N a b →
      a :* a :- N :* (b :* b) :+ (:- (a :+ a :+ T :* b)) :* a
        :+ (a :* a :+ T :* (a :* b) :+ N :* (b :* b))
    := con (+ 0)) refl t n a b ,
  solve 4 (λ T N a b →
      a :* b :+ b :* a :+ T :* (b :* b) :+ (:- (a :+ a :+ T :* b)) :* b :+ con (+ 0)
    := con (+ 0)) refl t n a b

------------------------------------------------------------------------
-- R[ω] is a commutative ring (componentwise laws by the solver)

infix 8 ⊖_
⊖_ : Q → Q
⊖ (a +ω b) = (- a) +ω (- b)

zeroQ oneQ : Q
zeroQ = 0# +ω 0#
oneQ  = 1# +ω 0#

open import Algebra.Structures _≋_ using (IsCommutativeRing)
import Relation.Binary.Structures as RS

private
  ≋-isEquivalence : RS.IsEquivalence _≋_
  ≋-isEquivalence = record
    { refl  = refl , refl
    ; sym   = λ (p , q) → sym p , sym q
    ; trans = λ (p , q) (p′ , q′) → trans p p′ , trans q q′ }
  open RS.IsEquivalence ≋-isEquivalence using () renaming (trans to ≋-trans)

  ⊕-cong : ∀ {x y u v} → x ≋ y → u ≋ v → (x ⊕ u) ≋ (y ⊕ v)
  ⊕-cong (p , q) (p′ , q′) = +-cong p p′ , +-cong q q′

  ⊗-cong : ∀ {x y u v} → x ≋ y → u ≋ v → (x ⊗ u) ≋ (y ⊗ v)
  ⊗-cong (p , q) (p′ , q′) =
    +-cong (*-cong p p′) (-‿cong (*-cong refl (*-cong q q′))) ,
    +-cong (+-cong (*-cong p q′) (*-cong q p′)) (*-cong refl (*-cong q q′))

  ⊖-cong : ∀ {x y} → x ≋ y → (⊖ x) ≋ (⊖ y)
  ⊖-cong (p , q) = -‿cong p , -‿cong q

  ⊗-assoc : ∀ x y z → ((x ⊗ y) ⊗ z) ≋ (x ⊗ (y ⊗ z))
  ⊗-assoc (a +ω b) (a′ +ω b′) (a″ +ω b″) =
    solve 8 (λ T N a b a′ b′ a″ b″ →
        (a :* a′ :- N :* (b :* b′)) :* a″ :- N :* ((a :* b′ :+ b :* a′ :+ T :* (b :* b′)) :* b″)
      := a :* (a′ :* a″ :- N :* (b′ :* b″)) :- N :* (b :* (a′ :* b″ :+ b′ :* a″ :+ T :* (b′ :* b″))))
      refl t n a b a′ b′ a″ b″ ,
    solve 8 (λ T N a b a′ b′ a″ b″ →
        (a :* a′ :- N :* (b :* b′)) :* b″ :+ (a :* b′ :+ b :* a′ :+ T :* (b :* b′)) :* a″
          :+ T :* ((a :* b′ :+ b :* a′ :+ T :* (b :* b′)) :* b″)
      := a :* (a′ :* b″ :+ b′ :* a″ :+ T :* (b′ :* b″)) :+ b :* (a′ :* a″ :- N :* (b′ :* b″))
          :+ T :* (b :* (a′ :* b″ :+ b′ :* a″ :+ T :* (b′ :* b″))))
      refl t n a b a′ b′ a″ b″

  ⊗-comm : ∀ x y → (x ⊗ y) ≋ (y ⊗ x)
  ⊗-comm (a +ω b) (a′ +ω b′) =
    solve 6 (λ T N a b a′ b′ → a :* a′ :- N :* (b :* b′) := a′ :* a :- N :* (b′ :* b))
      refl t n a b a′ b′ ,
    solve 6 (λ T N a b a′ b′ → a :* b′ :+ b :* a′ :+ T :* (b :* b′)
                             := a′ :* b :+ b′ :* a :+ T :* (b′ :* b)) refl t n a b a′ b′

  ⊗-identityˡ : ∀ x → (oneQ ⊗ x) ≋ x
  ⊗-identityˡ (a +ω b) =
    solve 4 (λ T N a b → con (+ 1) :* a :- N :* (con (+ 0) :* b) := a) refl t n a b ,
    solve 4 (λ T N a b → con (+ 1) :* b :+ con (+ 0) :* a :+ T :* (con (+ 0) :* b) := b) refl t n a b

  ⊗-distribˡ : ∀ x y z → (x ⊗ (y ⊕ z)) ≋ ((x ⊗ y) ⊕ (x ⊗ z))
  ⊗-distribˡ (a +ω b) (a′ +ω b′) (a″ +ω b″) =
    solve 8 (λ T N a b a′ b′ a″ b″ →
        a :* (a′ :+ a″) :- N :* (b :* (b′ :+ b″))
      := (a :* a′ :- N :* (b :* b′)) :+ (a :* a″ :- N :* (b :* b″)))
      refl t n a b a′ b′ a″ b″ ,
    solve 8 (λ T N a b a′ b′ a″ b″ →
        a :* (b′ :+ b″) :+ b :* (a′ :+ a″) :+ T :* (b :* (b′ :+ b″))
      := (a :* b′ :+ b :* a′ :+ T :* (b :* b′)) :+ (a :* b″ :+ b :* a″ :+ T :* (b :* b″)))
      refl t n a b a′ b′ a″ b″

order-isCommutativeRing : IsCommutativeRing _⊕_ _⊗_ ⊖_ zeroQ oneQ
order-isCommutativeRing = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = ≋-isEquivalence ; ∙-cong = ⊕-cong }
            ; assoc = λ { (a +ω b) (a′ +ω b′) (a″ +ω b″) → +-assoc a a′ a″ , +-assoc b b′ b″ } }
          ; identity = (λ { (a +ω b) → +-identityˡ a , +-identityˡ b })
                     , (λ { (a +ω b) → +-identityʳ a , +-identityʳ b }) }
        ; inverse = (λ { (a +ω b) → -‿inverseˡ a , -‿inverseˡ b })
                  , (λ { (a +ω b) → -‿inverseʳ a , -‿inverseʳ b })
        ; ⁻¹-cong = ⊖-cong }
      ; comm = λ { (a +ω b) (a′ +ω b′) → +-comm a a′ , +-comm b b′ } }
    ; *-cong = ⊗-cong
    ; *-assoc = ⊗-assoc
    ; *-identity = ⊗-identityˡ , (λ x → ≋-trans (⊗-comm x oneQ) (⊗-identityˡ x))
    ; distrib = ⊗-distribˡ
              , (λ x y z → ≋-trans (⊗-comm (y ⊕ z) x)
                   (≋-trans (⊗-distribˡ x y z) (⊕-cong (⊗-comm x y) (⊗-comm x z)))) }
  ; *-comm = ⊗-comm }

orderRing : CommutativeRing c ℓ
orderRing = record { isCommutativeRing = order-isCommutativeRing }
