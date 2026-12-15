{-# OPTIONS --safe --without-K #-}
-- The truncated polynomial ring A[X]/(Xⁿ) over any commutative ring.
--
-- Two polynomials are equal modulo Xⁿ when their first n coefficients
-- agree (`_≈[_]_`). Sums and negatives act coefficientwise. For products,
-- coefficient i of p·q involves only coefficients ≤ i of p
-- (`Base.coeff-*-cons`), so agreement below n is a congruence
-- (`*-congˡ`, `*-cong`). Every law of A[X] up to ≈ₚ implies the same
-- law modulo Xⁿ, so `truncated n` is a commutative ring with the
-- operations of `Base.polyRing`; no division or field structure is used.
-- Xⁿ ≡ 0 modulo Xⁿ (`Xⁿ≈0`), and `take n` is a normal form: p and q are
-- equal modulo Xⁿ iff take n p ≈ₚ take n q (`take-agree`, `agree-take`).
-- Universal property at nilpotents: if xⁿ = 0 in A then evaluation at x
-- respects equality modulo Xⁿ (`eval-agree`; it is a ring homomorphism
-- by `Base.eval-+`, `Base.eval-*`), since
--   eval p x = eval q x + xⁿ·r  whenever p ≡ q mod Xⁿ (`eval-difference`).
-- Constructive counterpart of the truncated scalar rings in OpenAI math
--   (pinned 2c4c41b), lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/
--   TruncatedRationalScalars.lean (there over ℚ; here any commutative ring).
-- Related: `Polynomial.Truncated` treats
-- multiplication by X on coefficient vectors.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §9
--   (power series; truncation as the quotient by (Xⁿ)).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.ListTruncated {c ℓ} (R : CommutativeRing c ℓ) where

open import Level using (_⊔_)
import Polynomial.ListRing R as B
open B hiding (+-cong; *-cong)
open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; 1#; refl; sym; trans; +-identityˡ; +-identityʳ; zeroʳ; zeroˡ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong; -‿cong to -ᴿ-cong)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring R) using (_^_)
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; z≤n; s≤s)
open import Data.List.Base using (List; []; _∷_; take)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary using (¬_; yes; no)
open import Data.Nat.Properties using (_<?_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R)

private
  A = Carrier
  +ʳ : ∀ {a y y′} → y ≈ y′ → a + y ≈ a + y′
  +ʳ e = +ᴿ-cong refl e
  *ʳ : ∀ {a y y′} → y ≈ y′ → a * y ≈ a * y′
  *ʳ e = *ᴿ-cong refl e

-- Equality modulo Xⁿ.
infix 4 _≈[_]_
record _≈[_]_ (p : Poly) (n : ℕ) (q : Poly) : Set ℓ where
  constructor agree
  field low : ∀ i → i < n → coeff p i ≈ coeff q i
open _≈[_]_ public

module _ {n : ℕ} where
  lift : ∀ {p q} → p ≈ₚ q → p ≈[ n ] q
  lift e = agree λ i _ → at e i

  refl′ : ∀ {p} → p ≈[ n ] p
  refl′ = agree λ i _ → refl

  sym′ : ∀ {p q} → p ≈[ n ] q → q ≈[ n ] p
  sym′ e = agree λ i lt → sym (low e i lt)

  trans′ : ∀ {p q r} → p ≈[ n ] q → q ≈[ n ] r → p ≈[ n ] r
  trans′ e f = agree λ i lt → trans (low e i lt) (low f i lt)

  +-cong′ : ∀ {p p′ q q′} → p ≈[ n ] p′ → q ≈[ n ] q′ → p +ₚ q ≈[ n ] p′ +ₚ q′
  +-cong′ {p} {p′} {q} {q′} e f = agree λ i lt → trans (coeff-+ p q i) (trans (+ᴿ-cong (low e i lt) (low f i lt)) (sym (coeff-+ p′ q′ i)))

  neg-cong′ : ∀ {p q} → p ≈[ n ] q → -ₚ p ≈[ n ] -ₚ q
  neg-cong′ {p} {q} e = agree λ i lt → trans (coeff-neg p i) (trans (-ᴿ-cong (low e i lt)) (sym (coeff-neg q i)))

-- Low coefficients of p·q depend only on low coefficients of p.
*-congˡ′ : ∀ n {p p′} q → p ≈[ n ] p′ → p *ₚ q ≈[ n ] p′ *ₚ q
*-congˡ′ zero q e = agree λ i ()
*-congˡ′ (suc n) {p} {p′} q e = agree λ i lt → step i lt
  where
  tails : tl p ≈[ n ] tl p′
  tails = agree λ j lt′ → trans (coeff-tl p j) (trans (low e (suc j) (s≤s lt′)) (sym (coeff-tl p′ j)))
  tail : ∀ i → i < suc n → coeff (0# ∷ tl p *ₚ q) i ≈ coeff (0# ∷ tl p′ *ₚ q) i
  tail zero _ = refl
  tail (suc j) (s≤s lt′) = low (*-congˡ′ n q tails) j lt′
  step : ∀ i → i < suc n → coeff (p *ₚ q) i ≈ coeff (p′ *ₚ q) i
  step i lt = begin
    coeff (p *ₚ q) i                                        ≈⟨ at (B.*-congˡ q (split p)) i ⟩
    coeff ((hd p ∷ tl p) *ₚ q) i                            ≈⟨ coeff-*-cons (hd p) (tl p) q i ⟩
    hd p * coeff q i + coeff (0# ∷ tl p *ₚ q) i             ≈⟨ +ᴿ-cong (*ᴿ-cong (low e 0 (s≤s z≤n)) refl) (tail i lt) ⟩
    hd p′ * coeff q i + coeff (0# ∷ tl p′ *ₚ q) i           ≈⟨ sym (coeff-*-cons (hd p′) (tl p′) q i) ⟩
    coeff ((hd p′ ∷ tl p′) *ₚ q) i                          ≈⟨ sym (at (B.*-congˡ q (split p′)) i) ⟩
    coeff (p′ *ₚ q) i                                       ∎

*-cong′ : ∀ n {p p′ q q′} → p ≈[ n ] p′ → q ≈[ n ] q′ → p *ₚ q ≈[ n ] p′ *ₚ q′
*-cong′ n {p} {p′} {q} {q′} e f =
  trans′ (*-congˡ′ n q e) (trans′ (lift (B.*-comm p′ q)) (trans′ (*-congˡ′ n p′ f) (lift (B.*-comm q′ p′))))

-- A[X]/(Xⁿ).
truncated : ℕ → CommutativeRing _ _
truncated n = record
  { Carrier = Poly ; _≈_ = λ p q → p ≈[ n ] q ; _+_ = _+ₚ_ ; _*_ = _*ₚ_ ; -_ = -ₚ_ ; 0# = [] ; 1# = const 1#
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record { refl = refl′ ; sym = sym′ ; trans = trans′ }
                ; ∙-cong = +-cong′ }
              ; assoc = λ p q r → lift (B.+-assoc p q r) }
            ; identity = (λ p → refl′) , (λ p → lift (+-identityʳₚ p)) }
          ; inverse = (λ p → lift (-ₚ-inverseˡ p)) , (λ p → lift (-ₚ-inverseʳ p))
          ; ⁻¹-cong = neg-cong′ }
        ; comm = λ p q → lift (B.+-comm p q) }
      ; *-cong = *-cong′ n
      ; *-assoc = λ p q r → lift (B.*-assoc p q r)
      ; *-identity = (λ p → lift (B.*-identityˡ p)) , (λ p → lift (B.*-identityʳ p))
      ; distrib = (λ p q r → lift (B.*-distribˡ p q r)) , (λ p q r → lift (B.*-distribʳ q r p)) }
    ; *-comm = λ p q → lift (B.*-comm p q) } }

------------------------------------------------------------------------
-- Xⁿ = 0 and the normal form take n

-- Xⁿ as a coefficient list: n zeros, then 1.
Xpow : ℕ → Poly
Xpow zero = 1# ∷ []
Xpow (suc n) = 0# ∷ Xpow n

Xⁿ≈0 : ∀ n → Xpow n ≈[ n ] []
Xⁿ≈0 n = agree (go n)
  where
  go : ∀ n i → i < n → coeff (Xpow n) i ≈ coeff [] i
  go (suc n) zero _ = refl
  go (suc n) (suc i) (s≤s lt) = go n i lt

coeff-take : ∀ n p i → i < n → coeff (take n p) i ≈ coeff p i
coeff-take (suc n) [] i lt = refl
coeff-take (suc n) (a ∷ p) zero lt = refl
coeff-take (suc n) (a ∷ p) (suc i) (s≤s lt) = coeff-take n p i lt

coeff-take-high : ∀ n p i → ¬ (i < n) → coeff (take n p) i ≈ 0#
coeff-take-high zero p i _ = refl
coeff-take-high (suc n) [] i _ = refl
coeff-take-high (suc n) (a ∷ p) zero ge = Data.Empty.⊥-elim (ge (s≤s z≤n))
  where import Data.Empty
coeff-take-high (suc n) (a ∷ p) (suc i) ge = coeff-take-high n p i (λ lt → ge (s≤s lt))

take-agree : ∀ n p → take n p ≈[ n ] p
take-agree n p = agree (coeff-take n p)

agree-take : ∀ n {p q} → p ≈[ n ] q → take n p ≈ₚ take n q
agree-take n {p} {q} e = coeffs go
  where
  go : ∀ i → coeff (take n p) i ≈ coeff (take n q) i
  go i with i <? n
  ... | yes lt = trans (coeff-take n p i lt) (trans (low e i lt) (sym (coeff-take n q i lt)))
  ... | no ge = trans (coeff-take-high n p i ge) (sym (coeff-take-high n q i ge))

------------------------------------------------------------------------
-- Evaluation at nilpotent elements

eval-difference : ∀ n {p q} x → p ≈[ n ] q → Σ A λ r → eval p x ≈ eval q x + x ^ n * r
eval-difference zero {p} {q} x e = eval p x + - eval q x , solve 2 (λ a b → a := b :+ con (Data.Integer.Base.+ 1) :* (a :+ :- b)) refl (eval p x) (eval q x)
  where import Data.Integer.Base
eval-difference (suc n) {p} {q} x e with eval-difference n {tl p} {tl q} x (agree λ j lt → trans (coeff-tl p j) (trans (low e (suc j) (s≤s lt)) (sym (coeff-tl q j))))
... | r , er = r , (begin
  eval p x                              ≈⟨ eval-cong x (split p) ⟩
  hd p + x * eval (tl p) x              ≈⟨ +ᴿ-cong (low e 0 (s≤s z≤n)) (*ʳ er) ⟩
  hd q + x * (eval (tl q) x + x ^ n * r) ≈⟨ solve 5 (λ h x t xn r → h :+ x :* (t :+ xn :* r) := (h :+ x :* t) :+ (x :* xn) :* r) refl (hd q) x (eval (tl q) x) (x ^ n) r ⟩
  (hd q + x * eval (tl q) x) + (x * x ^ n) * r ≈⟨ +ᴿ-cong (sym (eval-cong x (split q))) refl ⟩
  eval q x + x ^ suc n * r              ∎)

eval-agree : ∀ n {p q} x → x ^ n ≈ 0# → p ≈[ n ] q → eval p x ≈ eval q x
eval-agree n {p} {q} x nil e with eval-difference n x e
... | r , er = trans er (trans (+ʳ (*ᴿ-cong nil refl)) (trans (+ʳ (zeroˡ r)) (+-identityʳ _)))
