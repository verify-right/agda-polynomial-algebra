{-# OPTIONS --safe --without-K #-}
-- Division with remainder, greatest common divisors and Bézout
-- coefficients for polynomials over a discrete field.
--
-- F is a commutative ring with decidable equality and explicit inverses
-- of nonzero elements. Equality of polynomials is coefficientwise (`_≈ₚ_`).
--
--   * `monic-division`: the coefficient-vector division of agda-polynomial-
--     algebra `Polynomial.Monic` (`divide`, `reconstruct`) read as an
--     identity in F[X]: w ≈ₚ q·m + r for a monic m of degree d, with r of
--     length d (`compose-list` is the bridge).
--   * `divide`: for b of degree d, a ≈ₚ q·b + r with r of length d.
--     b = c·m with c the leading coefficient and m monic (`normalize`).
--   * `gcd`: extended Euclid. Returns g, s, t with g ≈ₚ s·a + t·b,
--     g ∣ a and g ∣ b; then every common divisor of a and b divides g
--     (`greatest`). Termination is structural in the length of b, because
--     remainders are strictly shorter than divisors.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §1, Theorem 1.1 (Euclidean algorithm) and Chapter II, §5
--   (principal ideal domains, g.c.d. as a linear combination).
-- Related formalizations: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `Polynomial.div_add_mod`/`Polynomial.degree_mod_lt`
--   (Mathlib/Algebra/Polynomial/FieldDivision.lean) and
--   `EuclideanDomain.gcd_eq_gcd_ab` (Mathlib/Algebra/EuclideanDomain/Basic.lean);
--   agda-hqc `HQC.PolynomialEuclid` (`extended`, `bezout-polynomial`,
--   `greatest`) is the special case of GF(2⁸) with equality of actions.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.Euclid {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityʳ; zeroʳ) renaming (*-identityʳ to *-1)
open import Polynomial.IntegerSolver Ring using (solve; _:=_; _:*_; con)
import Polynomial.IntegerSolver polyRing as P
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length; _++_)
import Data.List.Base
open import Data.Vec.Base as Vec using (Vec; toList; fromList; head; tail)
import Data.Vec.Properties as VecP
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise-≡⇒≡)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Polynomial.Monic Ring as M

open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

------------------------------------------------------------------------
-- Monic polynomials from coefficient vectors.

-- g₀ + g₁X + … + g_{d−1}X^{d−1} + X^d.
monic : ∀ {d} → Vec A d → Poly
monic g = toList g ++ (1# ∷ [])

private
  toList-ht : ∀ {p} (v : Vec A (suc p)) → toList v ≡ head v ∷ toList (tail v)
  toList-ht (x Vec.∷ xs) = refl

  ≡⇒≈ : ∀ {p q} → p ≡ q → p ≈ₚ q
  ≡⇒≈ refl = ≈-refl

-- restore g h r = h·m + r, as polynomials.
restore-list : ∀ {p} (g : Vec A p) h r → toList (M.restore g h r) ≈ₚ h · monic g +ₚ toList r
restore-list Vec.[] h Vec.[] = cons-cong (sym (*-1 h)) ≈-refl
restore-list (g Vec.∷ gs) h (r Vec.∷ rs) =
  cons-cong (CommutativeRing.+-comm Ring r (h * g)) (restore-list gs h rs)

-- compose g q r = q·m + r, as polynomials.
compose-list : ∀ {p n} (g : Vec A p) (q : Vec A n) r →
  toList (M.compose g q r) ≈ₚ toList q *ₚ monic g +ₚ toList r
compose-list g Vec.[] r = ≈-refl
compose-list {p} g (h Vec.∷ q) r = begin
  head R ∷ toList (M.compose g q (tail R))
    ≈⟨ cons-cong refl (compose-list g q (tail R)) ⟩
  head R ∷ (Q *ₚ m +ₚ toList (tail R))
    ≈⟨ cons-cong (sym (+-identityʳ (head R))) (+-comm (Q *ₚ m) (toList (tail R))) ⟩
  (head R ∷ toList (tail R)) +ₚ (0# ∷ Q *ₚ m)
    ≈⟨ +-cong (≈-trans (≡⇒≈ (sym (toList-ht R))) (restore-list g h r)) ≈-refl ⟩
  (h · m +ₚ toList r) +ₚ (0# ∷ Q *ₚ m)
    ≈⟨ P.solve 3 (λ x y z → (x P.:+ y) P.:+ z P.:= (x P.:+ z) P.:+ y) ≈-refl (h · m) (toList r) (0# ∷ Q *ₚ m) ⟩
  (h ∷ Q) *ₚ m +ₚ toList r ∎
  where
  R = M.restore g h r
  m = monic g
  Q = toList q

-- Trailing zeros do not change a polynomial.
pad-zeros : ∀ w d → w ++ Data.List.Base.replicate d 0# ≈ₚ w
pad-zeros [] d = coeffs (zeros d)
  where
  zeros : ∀ d n → coeff (Data.List.Base.replicate d 0#) n ≡ 0#
  zeros zero n = refl
  zeros (suc d) zero = refl
  zeros (suc d) (suc n) = zeros d n
pad-zeros (a ∷ w) d = cons-cong refl (pad-zeros w d)

-- Division by a monic polynomial: w ≈ₚ q·m + r with r of length d.
monic-division : ∀ {d} (g : Vec A d) w →
  w ≈ₚ toList (M.quotient g (fromList w)) *ₚ monic g +ₚ toList (M.remainder g (fromList w))
monic-division {d} g w = ≈-sym (≈-trans (≈-sym (compose-list g (M.quotient g v) (M.remainder g v)))
  (≈-trans (≡⇒≈ (trans (cong toList (Pointwise-≡⇒≡ (M.reconstruct g v)))
  (trans (VecP.toList-++ v (M.zeros d)) (trans (cong (_++ toList (M.zeros d)) (VecP.toList∘fromList w))
  (cong (w ++_) (VecP.toList-replicate d 0#))))))
  (pad-zeros w d)))
  where v = fromList w

------------------------------------------------------------------------
-- Normalizing to a monic polynomial.

-- (f 0, …, f (d−1)).
lowVec : (d : ℕ) → (ℕ → A) → Vec A d
lowVec zero f = Vec.[]
lowVec (suc d) f = f 0 Vec.∷ lowVec d (λ n → f (suc n))

monic-below : ∀ d f n → n < d → coeff (monic (lowVec d f)) n ≡ f n
monic-below (suc d) f zero _ = refl
monic-below (suc d) f (suc n) (s≤s lt) = monic-below d (λ k → f (suc k)) n lt

monic-top : ∀ d f → coeff (monic (lowVec d f)) d ≡ 1#
monic-top zero f = refl
monic-top (suc d) f = monic-top d (λ k → f (suc k))

monic-above : ∀ d f n → d < n → coeff (monic (lowVec d f)) n ≡ 0#
monic-above zero f (suc n) _ = refl
monic-above (suc d) f (suc n) (s≤s lt) = monic-above d (λ k → f (suc k)) n lt

------------------------------------------------------------------------
-- Monic normal form: b = c·m with c the leading coefficient of b.

module Normal {b d} (D : Degree b d) where
  c = lc D
  ci = proj₁ (inverse c (leading D))
  cci : c * ci ≡ 1#
  cci = proj₂ (inverse c (leading D))
  -- The lower coefficients of the monic associate m = c⁻¹·b.
  g : Vec A d
  g = lowVec d (λ n → ci * coeff b n)
  m = monic g

  b≈ : b ≈ₚ c · m
  b≈ = coeffs λ n → sym (trans (coeff-· c m n) (go n))
    where
    go : ∀ n → c * coeff m n ≡ coeff b n
    go n with ℕP.<-cmp n d
    ... | tri< lt _ _ = trans (cong (c *_) (monic-below d _ n lt))
      (trans (sym (CommutativeRing.*-assoc Ring c ci _)) (trans (cong (_* coeff b n) cci) (CommutativeRing.*-identityˡ Ring _)))
    ... | tri≈ _ refl _ = trans (cong (c *_) (monic-top d _)) (*-1 c)
    ... | tri> _ _ gt = trans (cong (c *_) (monic-above d _ n gt)) (trans (zeroʳ c) (sym (above D n gt)))

  m≈ : m ≈ₚ ci · b
  m≈ = ≈-sym (begin
    ci · b          ≈⟨ ·-cong refl b≈ ⟩
    ci · (c · m)    ≈⟨ ·-· ci c m ⟩
    (ci * c) · m    ≈⟨ ·-cong (trans (CommutativeRing.*-comm Ring ci c) cci) ≈-refl ⟩
    1# · m          ≈⟨ coeffs (λ n → trans (coeff-· 1# m n) (CommutativeRing.*-identityˡ Ring _)) ⟩
    m               ∎)

------------------------------------------------------------------------
-- Division with remainder.

record Division (a b : Poly) (d : ℕ) : Set where
  field
    quotient remainder : Poly
    equation : a ≈ₚ quotient *ₚ b +ₚ remainder
    short : length remainder ≡ d

divide : ∀ a b {d} → Degree b d → Division a b d
divide a b {d} D = record
  { quotient = ci · q₀
  ; remainder = r
  ; equation = begin
      a                        ≈⟨ monic-division g a ⟩
      q₀ *ₚ m +ₚ r             ≈⟨ +-cong (*-congʳ q₀ m≈) ≈-refl ⟩
      q₀ *ₚ (ci · b) +ₚ r      ≈⟨ +-cong (≈-trans (*-· q₀ ci b) (≈-sym (·-* ci q₀ b))) ≈-refl ⟩
      (ci · q₀) *ₚ b +ₚ r      ∎
  ; short = VecP.length-toList (M.remainder g (fromList a)) }
  where
  open Normal D
  q₀ = toList (M.quotient g (fromList a))
  r = toList (M.remainder g (fromList a))

------------------------------------------------------------------------
-- Greatest common divisors with Bézout coefficients.

record GCD (a b : Poly) : Set where
  field
    g s t : Poly
    bezout : g ≈ₚ s *ₚ a +ₚ t *ₚ b
    left : g ∣ a
    right : g ∣ b

-- Every common divisor divides the g.c.d.
greatest : ∀ {a b} (G : GCD a b) {d} → d ∣ a → d ∣ b → d ∣ GCD.g G
greatest G {d} (divides x ex) (divides y ey) = divides (s *ₚ x +ₚ t *ₚ y) (begin
  GCD.g G                       ≈⟨ GCD.bezout G ⟩
  s *ₚ _ +ₚ t *ₚ _              ≈⟨ +-cong (*-congʳ s ex) (*-congʳ t ey) ⟩
  s *ₚ (x *ₚ d) +ₚ t *ₚ (y *ₚ d) ≈⟨ P.solve 5 (λ s t x y d → s P.:* (x P.:* d) P.:+ t P.:* (y P.:* d) P.:= (s P.:* x P.:+ t P.:* y) P.:* d) ≈-refl s t x y d ⟩
  (s *ₚ x +ₚ t *ₚ y) *ₚ d       ∎)
  where
  s = GCD.s G
  t = GCD.t G

private
  finish : ∀ a b → Zero b → GCD a b
  finish a b z = record
    { g = a ; s = const 1# ; t = []
    ; bezout = ≈-sym (≈-trans (+-identityʳₚ (const 1# *ₚ a)) (*-identityˡ a))
    ; left = divides (const 1#) (≈-sym (*-identityˡ a))
    ; right = divides [] z }

  -- One Euclidean step: from gcd(b, r) with a = q·b + r to gcd(a, b).
  step : ∀ a b q r → a ≈ₚ q *ₚ b +ₚ r → GCD b r → GCD a b
  step a b q r e G = record
    { g = g ; s = t′ ; t = s′ +ₚ (-ₚ (t′ *ₚ q))
    ; bezout = begin
        g                                         ≈⟨ GCD.bezout G ⟩
        s′ *ₚ b +ₚ t′ *ₚ r                        ≈⟨ P.solve 5 (λ s t q b r → s P.:* b P.:+ t P.:* r P.:= t P.:* (q P.:* b P.:+ r) P.:+ (s P.:- t P.:* q) P.:* b) ≈-refl s′ t′ q b r ⟩
        t′ *ₚ (q *ₚ b +ₚ r) +ₚ (s′ +ₚ (-ₚ (t′ *ₚ q))) *ₚ b ≈⟨ +-cong (*-congʳ t′ (≈-sym e)) ≈-refl ⟩
        t′ *ₚ a +ₚ (s′ +ₚ (-ₚ (t′ *ₚ q))) *ₚ b    ∎
    ; left = divides (q *ₚ u +ₚ v) (begin
        a                         ≈⟨ e ⟩
        q *ₚ b +ₚ r               ≈⟨ +-cong (*-congʳ q eu) ev ⟩
        q *ₚ (u *ₚ g) +ₚ v *ₚ g   ≈⟨ P.solve 4 (λ q u v g → q P.:* (u P.:* g) P.:+ v P.:* g P.:= (q P.:* u P.:+ v) P.:* g) ≈-refl q u v g ⟩
        (q *ₚ u +ₚ v) *ₚ g        ∎)
    ; right = GCD.left G }
    where
    g = GCD.g G
    s′ = GCD.s G
    t′ = GCD.t G
    u = _∣_.quotient (GCD.left G)
    eu = _∣_.equation (GCD.left G)
    v = _∣_.quotient (GCD.right G)
    ev = _∣_.equation (GCD.right G)

  euclid : ∀ n a b → length b ≤ n → GCD a b
  euclid zero a [] _ = finish a [] ≈-refl
  euclid (suc n) a b le with view b
  ... | zero-poly z = finish a b z
  ... | degree d D lt = step a b (Division.quotient Dv) (Division.remainder Dv) (Division.equation Dv)
          (euclid n b (Division.remainder Dv) (subst (_≤ n) (sym (Division.short Dv)) (ℕP.≤-pred (ℕP.≤-trans lt le))))
    where Dv = divide a b D

gcd : ∀ a b → GCD a b
gcd a b = euclid (length b) a b ℕP.≤-refl
