{-# OPTIONS --safe --without-K #-}
-- Power sums of the reciprocal roots, computed from the coefficients.
--
-- For P(T) = 1 + Σ c_j T^j over a commutative ring, `powerSum P n` is defined by a₀ = 0 and
--     a_n = −n·c_n − Σ_{1 ≤ j < n} c_{n−j} a_j .
-- A(T) = Σ a_n T^n is the series with P·A = −T·P′ (`logDerivative`), and it is the only one (`powerSum-unique`).
-- Hence `powerSum` sends products to sums (`powerSum-*`), and `powerSum (∏ (1 − α_i T)) n` = Σ α_i^n for n ≥ 1
-- (`powerSum-factors`). No splitting field is used. The values alone give no bound on the moduli of the α_i.
-- These are Newton's identities (I. G. Macdonald, Symmetric Functions and Hall Polynomials, 2nd ed., I (2.11')).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.PowerSumRecursion {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality.Core as ≡
open import Polynomial.ListRing R
  hiding (+-comm; +-cong; +-assoc; *-cong; *-congˡ; *-congʳ; *-assoc; *-comm; *-distribˡ; *-distribʳ; *-identityˡ; *-identityʳ)
open CommutativeRing R hiding (zero)
open import Algebra.Properties.Ring ring using (-‿+-comm; -0#≈0#; -‿involutive; -‿distribˡ-*; -‿distribʳ-*)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_)
import Algebra.Properties.Group +-group as Group
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Interchange
import Relation.Binary.Reasoning.Setoid setoid as ≈-Reasoning

------------------------------------------------------------------------
-- The action of a polynomial on a sequence: (p ⊛ s) n = Σ_{i ≤ n} p_i s_{n−i}.

Series : Set c
Series = ℕ → Carrier

delay : Series → Series
delay f zero = 0#
delay f (suc n) = f n

infixr 7 _⊛_
_⊛_ : Poly → Series → Series
([] ⊛ s) n = 0#
((a ∷ p) ⊛ s) n = a * s n + delay (p ⊛ s) n

delay-cong : ∀ {f g} → (∀ n → f n ≈ g n) → ∀ n → delay f n ≈ delay g n
delay-cong e zero = refl
delay-cong e (suc n) = e n

delay-+ : ∀ f g n → delay (λ m → f m + g m) n ≈ delay f n + delay g n
delay-+ f g zero = sym (+-identityˡ 0#)
delay-+ f g (suc n) = refl

delay-* : ∀ a f n → delay (λ m → a * f m) n ≈ a * delay f n
delay-* a f zero = sym (zeroʳ a)
delay-* a f (suc n) = refl

delay-neg : ∀ f n → delay (λ m → - f m) n ≈ - delay f n
delay-neg f zero = sym -0#≈0#
delay-neg f (suc n) = refl

⊛-local : ∀ p {s t} n → (∀ m → m ≤ n → s m ≈ t m) → (p ⊛ s) n ≈ (p ⊛ t) n
⊛-local [] n e = refl
⊛-local (a ∷ p) zero e = +-congʳ (*-congˡ (e zero z≤n))
⊛-local (a ∷ p) (suc n) e = +-cong (*-congˡ (e (suc n) NP.≤-refl))
  (⊛-local p n (λ m m≤n → e m (NP.m≤n⇒m≤1+n m≤n)))

⊛-congˢ : ∀ p {s t} → (∀ n → s n ≈ t n) → ∀ n → (p ⊛ s) n ≈ (p ⊛ t) n
⊛-congˢ p e n = ⊛-local p n (λ m _ → e m)

⊛-hd : ∀ p s n → (p ⊛ s) n ≈ hd p * s n + delay (tl p ⊛ s) n
⊛-hd (a ∷ p) s n = refl
⊛-hd [] s n = sym (trans (+-cong (zeroˡ (s n)) (zero-delay n)) (+-identityˡ 0#))
  where
  zero-delay : ∀ m → delay ([] ⊛ s) m ≈ 0#
  zero-delay zero = refl
  zero-delay (suc m) = refl

⊛-+ˢ : ∀ p s t n → (p ⊛ (λ m → s m + t m)) n ≈ (p ⊛ s) n + (p ⊛ t) n
⊛-+ˢ [] s t n = sym (+-identityˡ 0#)
⊛-+ˢ (a ∷ p) s t n = trans
  (+-cong (distribˡ a (s n) (t n)) (trans (delay-cong (⊛-+ˢ p s t) n) (delay-+ (p ⊛ s) (p ⊛ t) n)))
  (Interchange.interchange _ _ _ _)

⊛-negˢ : ∀ p s n → (p ⊛ (λ m → - s m)) n ≈ - (p ⊛ s) n
⊛-negˢ [] s n = sym -0#≈0#
⊛-negˢ (a ∷ p) s n = trans
  (+-cong (sym (-‿distribʳ-* a (s n))) (trans (delay-cong (⊛-negˢ p s) n) (delay-neg (p ⊛ s) n)))
  (-‿+-comm _ _)

⊛-+ᵖ : ∀ p q s n → ((p +ₚ q) ⊛ s) n ≈ (p ⊛ s) n + (q ⊛ s) n
⊛-+ᵖ [] q s n = sym (+-identityˡ _)
⊛-+ᵖ (a ∷ p) [] s n = sym (+-identityʳ _)
⊛-+ᵖ (a ∷ p) (b ∷ q) s n = trans
  (+-cong (distribʳ (s n) a b) (trans (delay-cong (⊛-+ᵖ p q s) n) (delay-+ (p ⊛ s) (q ⊛ s) n)))
  (Interchange.interchange _ _ _ _)

⊛-· : ∀ a p s n → ((a · p) ⊛ s) n ≈ a * (p ⊛ s) n
⊛-· a [] s n = sym (zeroʳ a)
⊛-· a (b ∷ p) s n = trans
  (+-cong (*-assoc a b (s n)) (trans (delay-cong (⊛-· a p s) n) (delay-* a (p ⊛ s) n)))
  (sym (distribˡ a _ _))

⊛-assoc : ∀ p q s n → ((p *ₚ q) ⊛ s) n ≈ (p ⊛ (q ⊛ s)) n
⊛-assoc [] q s n = refl
⊛-assoc (a ∷ p) q s n = trans (⊛-+ᵖ (a · q) (0# ∷ p *ₚ q) s n) (+-cong (⊛-· a q s n)
  (trans (+-congʳ (zeroˡ (s n))) (trans (+-identityˡ _) (delay-cong (⊛-assoc p q s) n))))

⊛-zero : ∀ p s → p ≈ₚ [] → ∀ n → (p ⊛ s) n ≈ 0#
⊛-zero [] s e n = refl
⊛-zero (a ∷ p) s e n = trans (+-cong (trans (*-congʳ (at e 0)) (zeroˡ (s n))) (zero-tail n)) (+-identityˡ 0#)
  where
  zero-tail : ∀ m → delay (p ⊛ s) m ≈ 0#
  zero-tail zero = refl
  zero-tail (suc m) = ⊛-zero p s (coeffs λ k → at e (suc k)) m

⊛-congᵖ : ∀ {p q} s → p ≈ₚ q → ∀ n → (p ⊛ s) n ≈ (q ⊛ s) n
⊛-congᵖ {[]} {q} s e n = sym (⊛-zero q s (≈-sym e) n)
⊛-congᵖ {a ∷ p} {[]} s e n = ⊛-zero (a ∷ p) s e n
⊛-congᵖ {a ∷ p} {b ∷ q} s e n =
  +-cong (*-congʳ (at e 0)) (delay-cong (⊛-congᵖ {p} {q} s (coeffs λ k → at e (suc k))) n)

⊛-coeff : ∀ p r n → (p ⊛ coeff r) n ≈ coeff (p *ₚ r) n
⊛-coeff [] r n = refl
⊛-coeff (a ∷ p) r n = trans (+-congˡ (tail n)) (sym (coeff-*-cons a p r n))
  where
  tail : ∀ m → delay (p ⊛ coeff r) m ≈ coeff (0# ∷ p *ₚ r) m
  tail zero = refl
  tail (suc m) = ⊛-coeff p r m

hd-* : ∀ p q → hd p ≈ 1# → hd q ≈ 1# → hd (p *ₚ q) ≈ 1#
hd-* p q hp hq = trans (sym (⊛-coeff p q 0)) (trans (⊛-hd p (coeff q) 0)
  (trans (+-identityʳ _) (trans (*-cong hp hq) (*-identityˡ 1#))))

-- A sequence is determined by p ⊛ s when the constant coefficient of p is 1: triangular induction.
⊛-cancel : ∀ p {s t} → hd p ≈ 1# → (∀ n → (p ⊛ s) n ≈ (p ⊛ t) n) → ∀ n → s n ≈ t n
⊛-cancel p {s} {t} h e n = below n n NP.≤-refl
  where
  unit : ∀ x → hd p * x ≈ x
  unit x = trans (*-congʳ h) (*-identityˡ x)

  step : ∀ n → delay (tl p ⊛ s) n ≈ delay (tl p ⊛ t) n → s n ≈ t n
  step n d = trans (sym (unit (s n))) (trans
    (Group.∙-cancelʳ (delay (tl p ⊛ t) n) _ _
      (trans (+-congˡ (sym d)) (trans (sym (⊛-hd p s n)) (trans (e n) (⊛-hd p t n)))))
    (unit (t n)))

  below : ∀ n m → m ≤ n → s m ≈ t m
  below zero zero z≤n = step zero refl
  below (suc n) m m≤ with NP.m≤n⇒m<n∨m≡n m≤
  ... | inj₁ (ℕ.s≤s m≤n) = below n m m≤n
  ... | inj₂ ≡.refl = step (suc n) (⊛-local (tl p) n (below n))

------------------------------------------------------------------------
-- The operator T·d/dT.

θ : Poly → Poly
θ [] = []
θ (a ∷ p) = 0# ∷ (p +ₚ θ p)

×-zero : ∀ n → n × 0# ≈ 0#
×-zero zero = refl
×-zero (suc n) = trans (+-identityˡ _) (×-zero n)

coeff-θ : ∀ p n → coeff (θ p) n ≈ n × coeff p n
coeff-θ [] n = sym (×-zero n)
coeff-θ (a ∷ p) zero = refl
coeff-θ (a ∷ p) (suc n) = trans (coeff-+ p (θ p) n) (+-congˡ (coeff-θ p n))

------------------------------------------------------------------------
-- The recursion.

-- dot c (a_n ∷ a_{n−1} ∷ … ∷ a₁) = Σ_i c_i a_{n−i}.
private
  dot : Poly → Poly → Carrier
  dot [] h = 0#
  dot (x ∷ c) [] = 0#
  dot (x ∷ c) (y ∷ h) = x * y + dot c h

  history : Poly → ℕ → Poly
  history p zero = []
  history p (suc n) = (- (suc n × coeff p (suc n)) + - dot (tl p) (history p n)) ∷ history p n

powerSum : Poly → Series
powerSum p n = hd (history p n)

private
  dot-⊛ : ∀ p q n → dot q (history p n) ≈ (q ⊛ powerSum p) n
  dot-⊛ p [] n = refl
  dot-⊛ p (x ∷ q) zero = sym (trans (+-identityʳ _) (zeroʳ x))
  dot-⊛ p (x ∷ q) (suc n) = +-congˡ (dot-⊛ p q n)

powerSum-zero : ∀ p → powerSum p 0 ≈ 0#
powerSum-zero p = refl

-- a_{n+1} = −(n+1)·c_{n+1} − Σ_{i ≤ n} c_{i+1} a_{n−i}.
powerSum-suc : ∀ p n → powerSum p (suc n) ≈ - (suc n × coeff p (suc n)) + - (tl p ⊛ powerSum p) n
powerSum-suc p n = +-congˡ (-‿cong (dot-⊛ p (tl p) n))

-- P·A = −T·P′.
logDerivative : ∀ p → hd p ≈ 1# → ∀ n → (p ⊛ powerSum p) n ≈ - coeff (θ p) n
logDerivative p h n = trans (⊛-hd p (powerSum p) n)
  (trans (+-congʳ (trans (*-congʳ h) (*-identityˡ _))) (trans (go n) (-‿cong (sym (coeff-θ p n)))))
  where
  go : ∀ n → powerSum p n + delay (tl p ⊛ powerSum p) n ≈ - (n × coeff p n)
  go zero = trans (+-identityʳ 0#) (sym -0#≈0#)
  go (suc n) = trans (+-congʳ (powerSum-suc p n))
    (trans (+-assoc _ _ _) (trans (+-congˡ (-‿inverseˡ _)) (+-identityʳ _)))

powerSum-unique : ∀ p {s} → hd p ≈ 1# → (∀ n → (p ⊛ s) n ≈ - coeff (θ p) n) → ∀ n → s n ≈ powerSum p n
powerSum-unique p h e = ⊛-cancel p h (λ n → trans (e n) (sym (logDerivative p h n)))

------------------------------------------------------------------------
-- Products and factorisations.

θ-cong : ∀ {p q} → p ≈ₚ q → θ p ≈ₚ θ q
θ-cong {p} {q} e = coeffs λ n → trans (coeff-θ p n) (trans (×-cong n (at e n)) (sym (coeff-θ q n)))
  where
  ×-cong : ∀ n {x y} → x ≈ y → n × x ≈ n × y
  ×-cong zero e = refl
  ×-cong (suc n) e = +-cong e (×-cong n e)

θ-+ : ∀ p q → θ (p +ₚ q) ≈ₚ θ p +ₚ θ q
θ-+ p q = coeffs λ n → trans (coeff-θ (p +ₚ q) n) (trans (×-split n (coeff-+ p q n))
  (sym (trans (coeff-+ (θ p) (θ q) n) (+-cong (coeff-θ p n) (coeff-θ q n)))))
  where
  ×-split : ∀ n {x y z} → x ≈ y + z → n × x ≈ n × y + n × z
  ×-split zero e = sym (+-identityˡ 0#)
  ×-split (suc n) e = trans (+-cong e (×-split n e)) (Interchange.interchange _ _ _ _)

θ-· : ∀ a p → θ (a · p) ≈ₚ a · θ p
θ-· a p = coeffs λ n → trans (coeff-θ (a · p) n) (trans (×-scale n (coeff-· a p n))
  (sym (trans (coeff-· a (θ p) n) (*-congˡ (coeff-θ p n)))))
  where
  ×-scale : ∀ n {x y} → x ≈ a * y → n × x ≈ a * (n × y)
  ×-scale zero e = sym (zeroʳ a)
  ×-scale (suc n) e = trans (+-cong e (×-scale n e)) (sym (distribˡ a _ _))

θ-neg : ∀ p → θ (-ₚ p) ≈ₚ -ₚ θ p
θ-neg p = ≈-trans (θ-cong (neg-· p)) (≈-trans (θ-· (- 1#) p) (≈-sym (neg-· (θ p))))

-- Leibniz rule.
θ-* : ∀ p q → θ (p *ₚ q) ≈ₚ θ p *ₚ q +ₚ p *ₚ θ q
θ-* [] q = ≈-refl
θ-* (a ∷ p) q = begin
  θ (a · q +ₚ (0# ∷ p *ₚ q))
    ≈⟨ θ-+ (a · q) (0# ∷ p *ₚ q) ⟩
  θ (a · q) +ₚ (0# ∷ (p *ₚ q +ₚ θ (p *ₚ q)))
    ≈⟨ +-cong′ (θ-· a q) (cons-cong refl (+-cong′ ≈-refl (θ-* p q))) ⟩
  a · θ q +ₚ (0# ∷ (p *ₚ q +ₚ (θ p *ₚ q +ₚ p *ₚ θ q)))
    ≈⟨ +-cong′ ≈-refl (cons-cong (sym (+-identityʳ 0#)) (≈-trans (≈-sym (+-assoc′ (p *ₚ q) (θ p *ₚ q) (p *ₚ θ q)))
         (+-cong′ (≈-sym (P.distribʳ q p (θ p))) ≈-refl))) ⟩
  a · θ q +ₚ ((0# ∷ (p +ₚ θ p) *ₚ q) +ₚ (0# ∷ p *ₚ θ q))
    ≈⟨ Poly.x∙yz≈y∙xz (a · θ q) (0# ∷ (p +ₚ θ p) *ₚ q) (0# ∷ p *ₚ θ q) ⟩
  (0# ∷ (p +ₚ θ p) *ₚ q) +ₚ (a · θ q +ₚ (0# ∷ p *ₚ θ q))
    ≈⟨ +-cong′ (≈-sym (shift-* (p +ₚ θ p) q)) ≈-refl ⟩
  θ (a ∷ p) *ₚ q +ₚ (a ∷ p) *ₚ θ q ∎
  where
  module P = CommutativeRing polyRing
  module Poly where
    open import Algebra.Properties.CommutativeSemigroup P.+-commutativeSemigroup public
  open P using () renaming (+-cong to +-cong′; +-assoc to +-assoc′)
  open import Relation.Binary.Reasoning.Setoid P.setoid

powerSum-cong : ∀ {p q} → hd p ≈ 1# → p ≈ₚ q → ∀ n → powerSum p n ≈ powerSum q n
powerSum-cong {p} {q} h e = powerSum-unique q (trans (sym (trans (sym (coeff-hd p)) (trans (at e 0) (coeff-hd q)))) h)
  (λ n → trans (sym (⊛-congᵖ (powerSum p) e n)) (trans (logDerivative p h n) (-‿cong (at (θ-cong e) n))))
  where
  coeff-hd : ∀ r → coeff r 0 ≈ hd r
  coeff-hd _ = refl

powerSum-* : ∀ p q → hd p ≈ 1# → hd q ≈ 1# → ∀ n → powerSum (p *ₚ q) n ≈ powerSum p n + powerSum q n
powerSum-* p q hp hq n = sym (powerSum-unique (p *ₚ q) (hd-* p q hp hq) eq n)
  where
  sum : Series
  sum m = powerSum p m + powerSum q m

  part : ∀ u v → hd v ≈ 1# → ∀ n → ((u *ₚ v) ⊛ powerSum v) n ≈ - coeff (u *ₚ θ v) n
  part u v h n = trans (⊛-assoc u v (powerSum v) n) (trans (⊛-congˢ u (logDerivative v h) n)
    (trans (⊛-negˢ u (coeff (θ v)) n) (-‿cong (⊛-coeff u (θ v) n))))

  eq : ∀ n → ((p *ₚ q) ⊛ sum) n ≈ - coeff (θ (p *ₚ q)) n
  eq n = begin
    ((p *ₚ q) ⊛ sum) n
      ≈⟨ ⊛-+ˢ (p *ₚ q) (powerSum p) (powerSum q) n ⟩
    ((p *ₚ q) ⊛ powerSum p) n + ((p *ₚ q) ⊛ powerSum q) n
      ≈⟨ +-cong (trans (⊛-congᵖ (powerSum p) (*ₚ-comm p q) n) (part q p hp n)) (part p q hq n) ⟩
    - coeff (q *ₚ θ p) n + - coeff (p *ₚ θ q) n
      ≈⟨ -‿+-comm _ _ ⟩
    - (coeff (q *ₚ θ p) n + coeff (p *ₚ θ q) n)
      ≈⟨ -‿cong (+-congʳ (at (*ₚ-comm q (θ p)) n)) ⟩
    - (coeff (θ p *ₚ q) n + coeff (p *ₚ θ q) n)
      ≈⟨ -‿cong (sym (coeff-+ (θ p *ₚ q) (p *ₚ θ q) n)) ⟩
    - coeff (θ p *ₚ q +ₚ p *ₚ θ q) n
      ≈⟨ -‿cong (sym (at (θ-* p q) n)) ⟩
    - coeff (θ (p *ₚ q)) n ∎
    where
    open ≈-Reasoning
    *ₚ-comm = CommutativeRing.*-comm polyRing

-- 1 − α T.
linear : Carrier → Poly
linear α = 1# ∷ - α ∷ []

factors : List Carrier → Poly
factors = foldr (λ α p → linear α *ₚ p) (const 1#)

power : Carrier → ℕ → Carrier
power α zero = 1#
power α (suc n) = α * power α n

sumOfPowers : List Carrier → ℕ → Carrier
sumOfPowers αs n = foldr (λ α acc → power α n + acc) 0# αs

powerSum-linear : ∀ α n → powerSum (linear α) (suc n) ≈ power α (suc n)
powerSum-linear α zero = trans (powerSum-suc (linear α) 0)
  (trans (+-cong (trans (-‿cong (+-identityʳ (- α))) (-‿involutive α)) (trans (-‿cong low) -0#≈0#))
    (trans (+-identityʳ α) (sym (*-identityʳ α))))
  where
  low : (tl (linear α) ⊛ powerSum (linear α)) 0 ≈ 0#
  low = trans (+-identityʳ _) (zeroʳ (- α))
powerSum-linear α (suc n) = trans (powerSum-suc (linear α) (suc n))
  (trans (+-cong (trans (-‿cong (×-zero (suc (suc n)))) -0#≈0#) (-‿cong tail))
    (trans (+-identityˡ _) (trans (-‿cong (sym (-‿distribˡ-* α _)))
      (trans (-‿involutive _) (*-congˡ (powerSum-linear α n))))))
  where
  tail : (tl (linear α) ⊛ powerSum (linear α)) (suc n) ≈ - α * powerSum (linear α) (suc n)
  tail = +-identityʳ _

hd-factors : ∀ αs → hd (factors αs) ≈ 1#
hd-factors [] = refl
hd-factors (α ∷ αs) = hd-* (linear α) (factors αs) refl (hd-factors αs)

powerSum-factors : ∀ αs n → powerSum (factors αs) (suc n) ≈ sumOfPowers αs (suc n)
powerSum-factors [] n = sym (powerSum-unique (const 1#) {λ _ → 0#} refl eq (suc n))
  where
  eq : ∀ m → (const 1# ⊛ (λ _ → 0#)) m ≈ - coeff (θ (const 1#)) m
  eq m = trans (+-cong (zeroʳ 1#) (nothing m)) (trans (+-identityˡ 0#) (sym (trans (-‿cong (none m)) -0#≈0#)))
    where
    nothing : ∀ m → delay ([] ⊛ (λ _ → 0#)) m ≈ 0#
    nothing zero = refl
    nothing (suc m) = refl
    none : ∀ m → coeff (θ (const 1#)) m ≈ 0#
    none zero = refl
    none (suc m) = refl
powerSum-factors (α ∷ αs) n = trans (powerSum-* (linear α) (factors αs) refl (hd-factors αs) (suc n))
  (+-cong (powerSum-linear α n) (powerSum-factors αs n))
