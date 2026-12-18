{-# OPTIONS --safe --without-K #-}
-- Rational reconstruction and Padé approximation of polynomials over a
-- discrete field, by the early-stopped extended Euclidean algorithm.
--
-- Problem. Given m of degree n, a polynomial a and a bound k ≤ n, find
-- r and t ≠ 0 with
--   r ≡ t·a (mod m),   deg r < k,   deg t ≤ n − k.
-- Then r/t is a rational function agreeing with a modulo m. Berlekamp–Welch
-- and Gao decoding, Padé approximants (m = X^n) and the key equation of
-- Reed–Solomon decoding are instances.
--
-- Result (`reconstruct`): such r, t and s with r ≈ s·m + t·a exist. The
-- algorithm runs Euclid on (m, a mod m) and stops at the first remainder
-- ρᵢ of degree < k. It maintains ρᵢ ≈ σᵢ·m + τᵢ·a and the identity
-- deg τᵢ + deg ρᵢ₋₁ = n (`Step`), so the stopping τᵢ has degree n − deg ρᵢ₋₁ ≤ n − k.
-- Degrees are tracked exactly (`Degree`), strict bounds by `Below`.
-- Uniqueness (`unique`): any two solutions (r, t), (r′, t′) of the problem
-- satisfy r·t′ = r′·t, because r·t′ − r′·t is a multiple of m of degree < n,
-- hence zero; so the fraction r/t is determined by (m, a, k).
-- Reference: J. von zur Gathen and J. Gerhard, Modern Computer Algebra,
--   3rd ed., Cambridge University Press, 2013, Section 5.9 (Padé and rational
--   function reconstruction) and Lemma 5.15 (degrees in the extended
--   Euclidean algorithm).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.RationalReconstruction {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_
open import Algebra.Polynomial.Euclid isField _≟_ inverse using (Division; divide)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (zeroˡ; +-identityˡ; +-identityʳ)
  renaming (*-assoc to *-assocᴬ; *-identityʳ to *-idʳᴬ)
import Polynomial.IntegerSolver Ring as R
import Polynomial.IntegerSolver polyRing as P
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)

private
  integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  integral {a} {b} a≢0 b≢0 ab≡0 = a≢0 (trans (sym (*-idʳᴬ a))
    (trans (cong (a *_) (sym (proj₂ (inverse b b≢0))))
      (trans (sym (*-assocᴬ a b b′)) (trans (cong (_* b′) ab≡0) (zeroˡ b′)))))
    where b′ = proj₁ (inverse b b≢0)

open Domain integral using (degree-*; cancel)

------------------------------------------------------------------------
-- Strict degree bounds

-- deg p < n (every polynomial is below some n; 0 is below every n).
record Below (p : Poly) (n : ℕ) : Set where
  constructor below
  field vanish : ∀ i → n ≤ i → coeff p i ≡ 0#
open Below public

below-length : ∀ p → Below p (length p)
below-length p = below (go p)
  where
  go : ∀ p i → length p ≤ i → coeff p i ≡ 0#
  go [] i le = refl
  go (a ∷ p) (suc i) (s≤s le) = go p i le

below-mono : ∀ {p n n′} → n ≤ n′ → Below p n → Below p n′
below-mono le B = below λ i le′ → vanish B i (ℕP.≤-trans le le′)

degree-below : ∀ {p d} → Degree p d → Below p (suc d)
degree-below D = below λ i le → above D i le

below-degree : ∀ {p d n} → Degree p d → Below p n → d < n
below-degree {d = d} {n} D B with ℕP.<-cmp d n
... | tri< lt _ _ = lt
... | tri≈ _ refl _ = ⊥-elim (leading D (vanish B d ℕP.≤-refl))
... | tri> _ _ gt = ⊥-elim (leading D (vanish B d (ℕP.<⇒≤ gt)))

-- A polynomial of degree d plus a polynomial below d has degree d.
degree-+ : ∀ {p r d} → Degree p d → Below r d → Degree (p +ₚ r) d
degree-+ {p} {r} {d} D B = degree-at lead high
  where
  lead : coeff (p +ₚ r) d ≢ 0#
  lead z = leading D (trans (sym (+-identityʳ _)) (trans (cong (_+_ (coeff p d)) (sym (vanish B d ℕP.≤-refl))) (trans (sym (coeff-+ p r d)) z)))
  high : ∀ n → d < n → coeff (p +ₚ r) n ≡ 0#
  high n lt = trans (coeff-+ p r n) (trans (cong₂ _+_ (above D n lt) (vanish B n (ℕP.<⇒≤ lt))) (+-identityˡ 0#))

private
  neg-zero : ∀ c → - c ≡ 0# → c ≡ 0#
  neg-zero c h = trans (R.solve 1 (λ c → c R.:= R.:- (R.:- c)) refl c)
    (trans (cong -_ h) (R.solve 0 (R.:- R.con (+ 0) R.:= R.con (+ 0)) refl))

degree-neg : ∀ {p d} → Degree p d → Degree (-ₚ p) d
degree-neg {p} {d} D = degree-at (λ z → leading D (neg-zero _ (trans (sym (coeff-neg p d)) z)))
  (λ n lt → trans (coeff-neg p n) (trans (cong -_ (above D n lt)) (R.solve 0 (R.:- R.con (+ 0) R.:= R.con (+ 0)) refl)))

private
  u≤n∸k : ∀ {n k d u} → k ≤ d → d ℕ.+ u ≡ n → u ≤ n ℕ.∸ k
  u≤n∸k {n} {k} {d} {u} kd du = ℕP.m+n≤o⇒m≤o∸n u
    (subst (ℕ._≤ n) (ℕP.+-comm k u) (subst (k ℕ.+ u ≤_) du (ℕP.+-monoˡ-≤ u kd)))

  positive : ∀ {d d₂} e → d ≡ e ℕ.+ d₂ → d₂ < d → 1 ≤ e
  positive zero eq lt = ⊥-elim (ℕP.<-irrefl (sym eq) lt)
  positive (suc e) eq lt = s≤s z≤n

-- Polynomial identities of one Euclidean step.
rem-eq : ∀ ρ⁻ ρ q r → ρ⁻ ≈ₚ q *ₚ ρ +ₚ r → r ≈ₚ ρ⁻ +ₚ (-ₚ q) *ₚ ρ
rem-eq ρ⁻ ρ q r eq = ≈-sym (≈-trans (+-cong {ρ⁻} {q *ₚ ρ +ₚ r} {(-ₚ q) *ₚ ρ} {(-ₚ q) *ₚ ρ} eq ≈-refl)
  (P.solve 3 (λ q ρ r → (q P.:* ρ P.:+ r) P.:+ (P.:- q) P.:* ρ P.:= r) ≈-refl q ρ r))

step-eq : ∀ m a σ⁻ τ⁻ σ τ q ρ⁻ ρ r → ρ⁻ ≈ₚ σ⁻ *ₚ m +ₚ τ⁻ *ₚ a → ρ ≈ₚ σ *ₚ m +ₚ τ *ₚ a →
  r ≈ₚ ρ⁻ +ₚ (-ₚ q) *ₚ ρ → r ≈ₚ ((-ₚ q) *ₚ σ +ₚ σ⁻) *ₚ m +ₚ ((-ₚ q) *ₚ τ +ₚ τ⁻) *ₚ a
step-eq m a σ⁻ τ⁻ σ τ q ρ⁻ ρ r e⁻ e h = ≈-trans h (≈-trans
  (+-cong {ρ⁻} {σ⁻ *ₚ m +ₚ τ⁻ *ₚ a} {(-ₚ q) *ₚ ρ} {(-ₚ q) *ₚ (σ *ₚ m +ₚ τ *ₚ a)} e⁻ (*-congʳ (-ₚ q) e))
  (P.solve 7 (λ σ⁻ m τ⁻ a q σ τ → (σ⁻ P.:* m P.:+ τ⁻ P.:* a) P.:+ (P.:- q) P.:* (σ P.:* m P.:+ τ P.:* a)
     P.:= ((P.:- q) P.:* σ P.:+ σ⁻) P.:* m P.:+ ((P.:- q) P.:* τ P.:+ τ⁻) P.:* a) ≈-refl σ⁻ m τ⁻ a q σ τ))

init-eq : ∀ m a q a′ → a ≈ₚ q *ₚ m +ₚ a′ → a′ ≈ₚ (-ₚ q) *ₚ m +ₚ const 1# *ₚ a
init-eq m a q a′ eq = ≈-trans (≈-sym (≈-trans (+-cong {a} {q *ₚ m +ₚ a′} {(-ₚ q) *ₚ m} {(-ₚ q) *ₚ m} eq ≈-refl)
    (P.solve 3 (λ q m a′ → (q P.:* m P.:+ a′) P.:+ (P.:- q) P.:* m P.:= a′) ≈-refl q m a′)))
  (P.solve 3 (λ a q m → a P.:+ (P.:- q) P.:* m P.:= (P.:- q) P.:* m P.:+ P.con (+ 1) P.:* a) ≈-refl a q m)

-- Division with remainder below the divisor degree.
div : ∀ ρ⁻ ρ {d} → Degree ρ d →
  Σ Poly λ q → Σ Poly λ r → (ρ⁻ ≈ₚ q *ₚ ρ +ₚ r) × Below r d
div ρ⁻ ρ {d} D = Division.quotient dv , Division.remainder dv , Division.equation dv
  , subst (Below (Division.remainder dv)) (Division.short dv) (below-length (Division.remainder dv))
  where
  dv : Division ρ⁻ ρ d
  dv = divide ρ⁻ ρ D

-- From ρ⁻ = q·ρ + r with r below deg ρ: deg ρ⁻ = deg q + deg ρ.
quotient-degree : ∀ {ρ⁻ ρ q r d⁻ d} → Degree ρ⁻ d⁻ → Degree ρ d → ρ⁻ ≈ₚ q *ₚ ρ +ₚ r → Below r d → d < d⁻ →
  Σ ℕ λ e → Degree q e × d⁻ ≡ e ℕ.+ d
quotient-degree {ρ⁻} {ρ} {q} {r} {d⁻} {d} D⁻ D eq B lt with view q
... | zero-poly z = ⊥-elim (ℕP.<-asym lt (below-degree D⁻ small))
  where
  small : Below ρ⁻ d
  small = below λ i le → trans (at eq i) (trans (coeff-+ (q *ₚ ρ) r i)
    (trans (cong₂ _+_ (at (zero-* ρ z) i) (vanish B i le)) (+-identityˡ 0#)))
... | degree e E _ = e , E , degree-unique D⁻
    (degree-cong (≈-sym eq) (degree-+ (degree-* E D) (below-mono (ℕP.m≤n+m d e) B)))

------------------------------------------------------------------------
-- The early-stopped Euclidean algorithm

record Result (m a : Poly) (n k : ℕ) : Set where
  field
    r t s : Poly
    equation : r ≈ₚ s *ₚ m +ₚ t *ₚ a
    r-small : Below r k
    t-small : Below t (suc (n ℕ.∸ k))
    t-nonzero : ¬ Zero t

-- State: ρ⁻ = σ⁻·m + τ⁻·a and ρ = σ·m + τ·a, deg ρ⁻ = d ≥ k,
-- deg τ = u with d + u = n, deg τ⁻ ≤ u, deg ρ < d; f bounds deg ρ.
loop : ∀ {m a} n k → k ≤ n → ∀ f (ρ⁻ ρ τ⁻ τ σ⁻ σ : Poly) d u →
  ρ⁻ ≈ₚ σ⁻ *ₚ m +ₚ τ⁻ *ₚ a → ρ ≈ₚ σ *ₚ m +ₚ τ *ₚ a →
  Degree ρ⁻ d → k ≤ d → d ℕ.+ u ≡ n → Degree τ u → Below τ⁻ (suc u) →
  Below ρ d → Below ρ f → Result m a n k
loop {m} {a} n k kn f ρ⁻ ρ τ⁻ τ σ⁻ σ d u e⁻ e D⁻ kd du Dτ Bτ⁻ Bρ Bf with view ρ
... | zero-poly z = finish (below λ i _ → at z i)
  where
  finish : Below ρ k → Result m a n k
  finish B = record { r = ρ ; t = τ ; s = σ ; equation = e ; r-small = B
    ; t-small = below-mono (s≤s u≤) (degree-below Dτ) ; t-nonzero = degree-nonzero Dτ }
    where
    u≤ = u≤n∸k kd du
... | degree d₂ D₂ _ with d₂ ℕP.<? k
...   | yes lt = record { r = ρ ; t = τ ; s = σ ; equation = e
      ; r-small = below-mono lt (degree-below D₂)
      ; t-small = below-mono (s≤s u≤) (degree-below Dτ) ; t-nonzero = degree-nonzero Dτ }
  where
  u≤ = u≤n∸k kd du
...   | no ¬lt with f | Bf
...     | zero | B0 = ⊥-elim (leading D₂ (vanish B0 d₂ z≤n))
...     | suc f′ | Bs = loop {m} {a} n k kn f′ ρ r τ τ′ σ σ′ d₂ u′ e eq′ D₂ kd₂ du′ Dτ′ Bτ′ Br Bf′
  where
  kd₂ : k ≤ d₂
  kd₂ = ℕP.≮⇒≥ ¬lt
  d₂<d : d₂ < d
  d₂<d = below-degree D₂ Bρ
  dv = div ρ⁻ ρ D₂
  q = proj₁ dv
  r = proj₁ (proj₂ dv)
  eq₁ : ρ⁻ ≈ₚ q *ₚ ρ +ₚ r
  eq₁ = proj₁ (proj₂ (proj₂ dv))
  Br : Below r d₂
  Br = proj₂ (proj₂ (proj₂ dv))
  qd = quotient-degree {ρ⁻} {ρ} {q} {r} D⁻ D₂ eq₁ Br d₂<d
  e₀ = proj₁ qd
  Eq = proj₁ (proj₂ qd)
  deq : d ≡ e₀ ℕ.+ d₂
  deq = proj₂ (proj₂ qd)
  1≤e₀ : 1 ≤ e₀
  1≤e₀ = positive e₀ deq d₂<d
  u′ = e₀ ℕ.+ u
  du′ : d₂ ℕ.+ u′ ≡ n
  du′ = trans (sym (ℕP.+-assoc d₂ e₀ u)) (trans (cong (ℕ._+ u) (ℕP.+-comm d₂ e₀)) (trans (cong (ℕ._+ u) (sym deq)) du))
  τ′ = (-ₚ q) *ₚ τ +ₚ τ⁻
  σ′ = (-ₚ q) *ₚ σ +ₚ σ⁻
  Bτ⁻′ : Below τ⁻ u′
  Bτ⁻′ = below-mono (ℕP.+-monoˡ-≤ u 1≤e₀) Bτ⁻
  Dτ′ : Degree τ′ u′
  Dτ′ = degree-+ {p = (-ₚ q) *ₚ τ} {r = τ⁻} (degree-* {p = -ₚ q} {q = τ} (degree-neg {p = q} Eq) Dτ) Bτ⁻′
  Bτ′ : Below τ (suc u′)
  Bτ′ = below-mono (s≤s (ℕP.m≤n+m u e₀)) (degree-below Dτ)
  Bf′ : Below r f′
  Bf′ = below-mono (ℕP.≤-pred (below-degree D₂ Bs)) Br
  eq′ : r ≈ₚ σ′ *ₚ m +ₚ τ′ *ₚ a
  eq′ = step-eq m a σ⁻ τ⁻ σ τ q ρ⁻ ρ r e⁻ e (rem-eq ρ⁻ ρ q r eq₁)

-- Rational reconstruction: r ≡ t·a (mod m), deg r < k, deg t ≤ n − k, t ≠ 0.
reconstruct : ∀ m a n k → Degree m n → k ≤ n → Result m a n k
reconstruct m a n k Dm kn = loop {m} {a} n k kn n m a′ [] (const 1#) (const 1#) (-ₚ q₀) n 0
  (P.solve 2 (λ m a → m P.:= P.con (+ 1) P.:* m P.:+ P.con (+ 0) P.:* a) ≈-refl m a)
  eq₀
  Dm kn (ℕP.+-identityʳ n) D1 (below λ _ _ → refl) Ba Ba
  where
  dv = div a m Dm
  q₀ = proj₁ dv
  a′ = proj₁ (proj₂ dv)
  Ba : Below a′ n
  Ba = proj₂ (proj₂ (proj₂ dv))
  eq₀ : a′ ≈ₚ (-ₚ q₀) *ₚ m +ₚ const 1# *ₚ a
  eq₀ = init-eq m a q₀ a′ (proj₁ (proj₂ (proj₂ dv)))
  D1 : Degree (const 1#) 0
  D1 = degree-at 1≢0 (λ { (suc n) _ → refl })

------------------------------------------------------------------------
-- Uniqueness: the rational function r/t is determined by (m, a, k)

below-+ : ∀ {p r n} → Below p n → Below r n → Below (p +ₚ r) n
below-+ {p} {r} Bp Br = below λ i le → trans (coeff-+ p r i) (trans (cong₂ _+_ (vanish Bp i le) (vanish Br i le)) (+-identityˡ 0#))

below-neg : ∀ {p n} → Below p n → Below (-ₚ p) n
below-neg {p} B = below λ i le → trans (coeff-neg p i) (trans (cong -_ (vanish B i le))
  (R.solve 0 (R.:- R.con (+ 0) R.:= R.con (+ 0)) refl))

-- deg p ≤ a and deg q ≤ b give deg p·q ≤ a + b.
below-* : ∀ {p q a b} → Below p (suc a) → Below q (suc b) → Below (p *ₚ q) (suc (a ℕ.+ b))
below-* {p} {q} {a} {b} Bp Bq with view p | view q
... | zero-poly z | _ = below λ i _ → at (zero-* q z) i
... | degree d D _ | zero-poly z = below λ i _ → trans (at (*-congʳ p z) i) (at (*-zeroʳ p) i)
... | degree d D _ | degree e E _ = below-mono (s≤s (ℕP.+-mono-≤ (ℕP.≤-pred (below-degree D Bp)) (ℕP.≤-pred (below-degree E Bq))))
  (degree-below (degree-* D E))

-- A bound-k polynomial times a bound-(w+1) polynomial is below k + w.
prod-below : ∀ k w n {x y} → k ℕ.+ w ≡ n → Below x k → Below y (suc w) → Below (x *ₚ y) n
prod-below zero w n {x} {y} kw Bx By = below λ i _ → at (zero-* {x} y (coeffs λ j → vanish Bx j z≤n)) i
prod-below (suc k′) w n kw Bx By = subst (Below _) kw (below-* Bx By)

-- Two reconstructions of the same (m, a, k) give the same fraction: r·t′ = r′·t.
unique : ∀ {m a n k r s t r′ s′ t′} → Degree m n → k ≤ n →
  r ≈ₚ s *ₚ m +ₚ t *ₚ a → r′ ≈ₚ s′ *ₚ m +ₚ t′ *ₚ a →
  Below r k → Below t (suc (n ℕ.∸ k)) → Below r′ k → Below t′ (suc (n ℕ.∸ k)) →
  r *ₚ t′ ≈ₚ r′ *ₚ t
unique {m} {a} {n} {k} {r} {s} {t} {r′} {s′} {t′} Dm kn e e′ Br Bt Br′ Bt′ = result (view c)
  where
  kw : k ℕ.+ (n ℕ.∸ k) ≡ n
  kw = ℕP.m+[n∸m]≡n kn
  D : Poly
  D = r *ₚ t′ +ₚ (-ₚ (r′ *ₚ t))
  BD : Below D n
  BD = below-+ (prod-below k (n ℕ.∸ k) n kw Br Bt′) (below-neg (prod-below k (n ℕ.∸ k) n kw Br′ Bt))
  c : Poly
  c = s *ₚ t′ +ₚ (-ₚ (s′ *ₚ t))
  eqD : D ≈ₚ c *ₚ m
  eqD = ≈-trans (+-cong {r *ₚ t′} {(s *ₚ m +ₚ t *ₚ a) *ₚ t′} { -ₚ (r′ *ₚ t)} { -ₚ ((s′ *ₚ m +ₚ t′ *ₚ a) *ₚ t)}
      (*-congˡ t′ e) (neg-cong (*-congˡ t e′)))
    (P.solve 6 (λ s m t a t′ s′ → (s P.:* m P.:+ t P.:* a) P.:* t′ P.:+ P.:- ((s′ P.:* m P.:+ t′ P.:* a) P.:* t)
        P.:= (s P.:* t′ P.:+ P.:- (s′ P.:* t)) P.:* m) ≈-refl s m t a t′ s′)
  result : View c → r *ₚ t′ ≈ₚ r′ *ₚ t
  result (zero-poly z) = sub-zero (r *ₚ t′) (r′ *ₚ t) (≈-trans eqD (zero-* m z))
  result (degree e₀ E _) = ⊥-elim (ℕP.<⇒≱ (below-degree (degree-cong (≈-sym eqD) (degree-* E Dm)) BD) (ℕP.m≤n+m n e₀))

------------------------------------------------------------------------
-- Decoding by rational reconstruction (the algebraic core of Gao and
-- Berlekamp–Welch decoding of Reed–Solomon codes)
--
-- Let f be the transmitted message polynomial (deg f < k₀) and a the
-- received polynomial reduced modulo m = Π(X − αᵢ) (so a ≡ f at every
-- error-free position). An error locator E of degree ≤ e vanishes at the
-- error positions, i.e. m ∣ E·(a − f). If n = deg m ≥ k₀ + 2e, the
-- early-stopped Euclid run with bound k = k₀ + e returns (r, t) with
-- r = f·t: the message is the exact quotient r/t (`decode`).
-- Proof: (f·E, E) solves the reconstruction problem, so by `unique`
-- r·E = f·E·t; cancel E ≠ 0.
-- Reference: S. Gao, A new algorithm for decoding Reed–Solomon codes, in
--   Communications, Information and Network Security, Kluwer, 2003, 55–68;
--   L. Welch and E. Berlekamp, Error correction for algebraic block codes,
--   US Patent 4,633,470 (1986).

decode-with : ∀ {m a n k₀ e f E c} → Degree m n → (le : k₀ ℕ.+ e ℕ.+ e ≤ n) →
  (R : Result m a n (k₀ ℕ.+ e)) → Below f k₀ → Below E (suc e) → ¬ Zero E → E *ₚ (a +ₚ (-ₚ f)) ≈ₚ c *ₚ m →
  Result.r R ≈ₚ f *ₚ Result.t R
decode-with {m} {a} {n} {k₀} {e} {f} {E} {c} Dm le R Bf BE nz eqE = ≈-trans (cancel E nz step₂) (≈-refl)
  where
  k = k₀ ℕ.+ e
  kn : k ≤ n
  kn = ℕP.≤-trans (ℕP.m≤m+n k e) le
  r = Result.r R
  t = Result.t R
  e≤ : e ≤ n ℕ.∸ k
  e≤ = ℕP.m+n≤o⇒m≤o∸n e (subst (ℕ._≤ n) (ℕP.+-comm k e) le)
  BE′ : Below E (suc (n ℕ.∸ k))
  BE′ = below-mono (s≤s e≤) BE
  Bfe : Below (f *ₚ E) k
  Bfe = prod-below k₀ e k refl Bf BE
  eq′ : f *ₚ E ≈ₚ (-ₚ c) *ₚ m +ₚ E *ₚ a
  eq′ = ≈-trans (P.solve 3 (λ f E a → f P.:* E P.:= E P.:* a P.:+ P.:- (E P.:* (a P.:+ P.:- f))) ≈-refl f E a)
    (≈-trans (+-cong {E *ₚ a} {E *ₚ a} {(-ₚ (E *ₚ (a +ₚ (-ₚ f))))} {(-ₚ (c *ₚ m))} ≈-refl (neg-cong eqE))
      (P.solve 4 (λ E a c m → E P.:* a P.:+ P.:- (c P.:* m) P.:= (P.:- c) P.:* m P.:+ E P.:* a) ≈-refl E a c m))
  fe-t : r *ₚ E ≈ₚ (f *ₚ E) *ₚ t
  fe-t = unique {m} {a} {n} {k} {r} {Result.s R} {t} {f *ₚ E} {(-ₚ c)} {E} Dm kn (Result.equation R) eq′
    (Result.r-small R) (Result.t-small R) Bfe BE′
  step₂ : E *ₚ r ≈ₚ E *ₚ (f *ₚ t)
  step₂ = ≈-trans (*-comm E r) (≈-trans fe-t (≈-trans (*-assoc f E t) (≈-trans (*-congʳ f (*-comm E t)) (≈-trans (≈-sym (*-assoc f t E)) (≈-trans (*-comm (f *ₚ t) E) ≈-refl)))))

decode : ∀ {m a n k₀ e f E c} → (Dm : Degree m n) → (le : k₀ ℕ.+ e ℕ.+ e ≤ n) →
  Below f k₀ → Below E (suc e) → ¬ Zero E → E *ₚ (a +ₚ (-ₚ f)) ≈ₚ c *ₚ m →
  Result.r (reconstruct m a n (k₀ ℕ.+ e) Dm (ℕP.≤-trans (ℕP.m≤m+n (k₀ ℕ.+ e) e) le))
  ≈ₚ f *ₚ Result.t (reconstruct m a n (k₀ ℕ.+ e) Dm (ℕP.≤-trans (ℕP.m≤m+n (k₀ ℕ.+ e) e) le))
decode {m} {a} {n} {k₀} {e} {f} {E} {c} Dm le Bf BE nz eqE = decode-with {m} {a} {n} {k₀} {e} {f} {E} {c} Dm le (reconstruct m a n (k₀ ℕ.+ e) Dm (ℕP.≤-trans (ℕP.m≤m+n (k₀ ℕ.+ e) e) le)) Bf BE nz eqE
