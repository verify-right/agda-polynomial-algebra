{-# OPTIONS --safe --without-K #-}
-- Linear recurrences of a finite sequence and Padé approximation.
--
-- A sequence a₀, …, a_{N−1} is the polynomial a = Σ aᵢXⁱ. A connection
-- polynomial of length d for a (an LFSR of length d generating the
-- sequence) is a polynomial c with c₀ = 1, deg c ≤ d, such that
--   c·a ≡ r (mod X^N) with deg r < d,
-- that is, the coefficients of c·a at the positions d, …, N − 1 vanish
-- (`Connection`, `gap`): Σ_{i=0}^{d} cᵢ·a_{j−i} = 0 for d ≤ j < N.
-- The spec carries the remainder r and the multiple s of X^N explicitly,
-- r = s·X^N + c·a, so it is the problem of
-- `RationalReconstruction.reconstruct` with m = X^N and k = d.
--
-- * `connection-mono`: a connection of length d is one of length d′ ≥ d,
--   so the lengths of connections are upward closed; `Minimal` is the
--   linear complexity.
-- * `connection-unique`: if 2d ≤ N, two connections c, c′ of length d have
--   r·c′ = r′·c: the rational function r/c is determined by the data. By
--   `RationalReconstruction.unique`.
-- * `euclid-agrees`: the early-stopped Euclidean run on (X^N, a) with
--   k = d returns (r, t) with r_c·t = r·c for every connection c of length d.
-- * `normalize`: if t₀ ≠ 0 the scaled t₀⁻¹·t is a connection polynomial of
--   length N − k (`from-result`; needs 2k ≤ N).
-- The normalization t₀ ≠ 0 is a hypothesis: a Euclidean output with
-- t₀ = 0 is not a connection polynomial (the transient case). No example
-- with a connection of length d, 2d ≤ N and t₀ = 0 occurs in an exhaustive
-- check of 646 sequences over 𝔽₂, 𝔽₃, 𝔽₅ (N ≤ 6); it is not proved here.
-- Reference: J. L. Massey, Shift-register synthesis and BCH decoding,
--   IEEE Trans. Information Theory 15 (1969), 122–127; J. L. Dornstetter,
--   On the equivalence between Berlekamp's and Euclid's algorithms, IEEE
--   Trans. Information Theory 33 (1987), 428–431.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.LinearRecurrence {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as P
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; shift)
open import Algebra.Polynomial.RationalReconstruction isField _≟_ inverse 1≢0
  using (Below; below; vanish; below-mono; Result; unique)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
open import Data.List.Base using (_∷_; [])
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)

-- X^N.
xpow : ℕ → Poly
xpow zero = const 1#
xpow (suc n) = 0# ∷ xpow n

xpow-degree : ∀ n → Degree (xpow n) n
xpow-degree zero = degree-at 1≢0 λ { (suc n) _ → refl }
xpow-degree (suc n) = shift (xpow-degree n)

-- Multiples of X^N have no coefficients below N.
coeff-xpow : ∀ N s j → j < N → coeff (s *ₚ xpow N) j ≡ 0#
coeff-xpow zero s j ()
coeff-xpow (suc N) s zero lt = trans (at (*-shift s (xpow N)) zero) refl
coeff-xpow (suc N) s (suc j) (s≤s lt) = trans (at (*-shift s (xpow N)) (suc j)) (coeff-xpow N s j lt)

record Connection (d N : ℕ) (a c : Poly) : Set where
  field
    constant : coeff c 0 ≡ 1#
    c-small : Below c (suc d)
    r s : Poly
    equation : r ≈ₚ s *ₚ xpow N +ₚ c *ₚ a
    r-small : Below r d

-- The coefficients of c·a at the positions d, …, N − 1 vanish.
gap : ∀ {d N a c} → Connection d N a c → ∀ j → d ≤ j → j < N → coeff (c *ₚ a) j ≡ 0#
gap {d} {N} {a} {c} C j dj jN = trans (sym (+-identityˡ′ _)) (trans (cong (_+ coeff (c *ₚ a) j) (sym (coeff-xpow N (Connection.s C) j jN)))
  (trans (sym (coeff-+ (Connection.s C *ₚ xpow N) (c *ₚ a) j)) (trans (sym (at (Connection.equation C) j)) (vanish (Connection.r-small C) j dj))))
  where +-identityˡ′ = λ x → CommutativeRing.+-identityˡ Ring x

connection-mono : ∀ {d d′ N a c} → d ≤ d′ → Connection d N a c → Connection d′ N a c
connection-mono le C = record
  { constant = Connection.constant C ; c-small = below-mono (s≤s le) (Connection.c-small C)
  ; r = Connection.r C ; s = Connection.s C ; equation = Connection.equation C
  ; r-small = below-mono le (Connection.r-small C) }

-- The linear complexity: the least length of a connection polynomial.
record Minimal (N : ℕ) (a c : Poly) (d : ℕ) : Set where
  field
    connection : Connection d N a c
    least : ∀ {d′ c′} → Connection d′ N a c′ → d ≤ d′

-- Two connections of the same length d ≤ N/2 define the same fraction.
connection-unique : ∀ {d N a c c′} → d ℕ.+ d ≤ N → (C : Connection d N a c) → (C′ : Connection d N a c′) →
  Connection.r C *ₚ c′ ≈ₚ Connection.r C′ *ₚ c
connection-unique {d} {N} {a} {c} {c′} 2d C C′ = unique {xpow N} {a} {N} {d} {Connection.r C} {Connection.s C} {c} {Connection.r C′} {Connection.s C′} {c′} (xpow-degree N) d≤N
  (Connection.equation C) (Connection.equation C′) (Connection.r-small C) (small C) (Connection.r-small C′) (small C′)
  where
  d≤N : d ≤ N
  d≤N = ℕP.≤-trans (ℕP.m≤m+n d d) 2d
  d≤N-d : d ≤ N ℕ.∸ d
  d≤N-d = ℕP.m+n≤o⇒m≤o∸n d 2d
  small : ∀ {x} → Connection d N a x → Below x (suc (N ℕ.∸ d))
  small C = below-mono (s≤s d≤N-d) (Connection.c-small C)

-- The Euclidean run on (X^N, a) with k = d agrees with every connection of length d.
euclid-agrees : ∀ {d N a c} → d ℕ.+ d ≤ N → (C : Connection d N a c) → (R : Result (xpow N) a N d) →
  Connection.r C *ₚ Result.t R ≈ₚ Result.r R *ₚ c
euclid-agrees {d} {N} {a} {c} 2d C R = unique {xpow N} {a} {N} {d} {Connection.r C} {Connection.s C} {c} {Result.r R} {Result.s R} {Result.t R} (xpow-degree N) d≤N
  (Connection.equation C) (Result.equation R) (Connection.r-small C)
  (below-mono (s≤s d≤N-d) (Connection.c-small C)) (Result.r-small R) (Result.t-small R)
  where
  d≤N : d ≤ N
  d≤N = ℕP.≤-trans (ℕP.m≤m+n d d) 2d
  d≤N-d : d ≤ N ℕ.∸ d
  d≤N-d = ℕP.m+n≤o⇒m≤o∸n d 2d

------------------------------------------------------------------------
-- Normalization of a Euclidean output

private
  coeff-const* : ∀ κ p j → coeff (const κ *ₚ p) j ≡ κ * coeff p j
  coeff-const* κ p j = trans (at (CommutativeRing.*-comm polyRing (const κ) p) j)
    (trans (at (*-const p κ) j) (coeff-· κ p j))

  below-const* : ∀ {κ p n} → Below p n → Below (const κ *ₚ p) n
  below-const* {κ} {p} B = below λ j le → trans (coeff-const* κ p j) (trans (cong (κ *_) (vanish B j le)) (CommutativeRing.zeroʳ Ring κ))

-- If t₀ ≠ 0, then t₀⁻¹·t is a connection polynomial of length N − k.
from-result : ∀ {N k a} → k ℕ.+ k ≤ N → (R : Result (xpow N) a N k) → coeff (Result.t R) 0 ≢ 0# →
  Σ Poly λ c → Connection (N ℕ.∸ k) N a c
from-result {N} {k} {a} 2k R t₀≢0 = const κ *ₚ t , record
  { constant = trans (coeff-const* κ t 0) (trans (CommutativeRing.*-comm Ring κ (coeff t 0)) (proj₂ (inverse (coeff t 0) t₀≢0)))
  ; c-small = below-const* (Result.t-small R)
  ; r = const κ *ₚ Result.r R
  ; s = const κ *ₚ Result.s R
  ; equation = ≈-trans (*-congʳ (const κ) (Result.equation R))
      (P.solve 5 (λ K s X t a → K P.:* (s P.:* X P.:+ t P.:* a) P.:= (K P.:* s) P.:* X P.:+ (K P.:* t) P.:* a) ≈-refl (const κ) (Result.s R) (xpow N) t a)
  ; r-small = below-mono k≤N-k (below-const* (Result.r-small R)) }
  where
  t = Result.t R
  κ = proj₁ (inverse (coeff t 0) t₀≢0)
  k≤N-k : k ≤ N ℕ.∸ k
  k≤N-k = ℕP.m+n≤o⇒m≤o∸n k 2k
