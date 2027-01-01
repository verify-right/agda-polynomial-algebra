{-# OPTIONS --safe --without-K #-}
-- Weighted sums over the monic polynomials of a finite field, and the degree identity
-- n · Σ_{deg f = n} w(f) = Σ_{r=1}^{n} S_r · Σ_{deg g = n−r} w(g).
--
-- Let F be a finite field with q elements and w a multiplicative weight on monic polynomials with values in a
-- commutative ring R: w(1) = 1 and w(gh) = w(g)w(h) for monic g, h. Put
--   Lw n   = Σ_{f monic, deg f = n} w(f)                           (`Lw`),
--   S_r    = Σ_{(π,h), π monic irreducible, h ≥ 1, h·deg π = r} deg π · w(π)^h   (`S`).
-- `degree-identity`: n · Lw n = Σ_{r<n} S_{r+1} · Lw (n − (r+1)).
-- In series form this is T·L′ = L·Σ S_r T^r modulo T^(M+1) for L = Σ_{n ≤ M} Lw n · Tⁿ.
-- `point-identity`: the power sums of L satisfy powerSum L r = −S_r for 1 ≤ r ≤ M (`Polynomial.LogDerivativeSeries`).
--
-- Proof. The factorisation identity `Algebra.Polynomial.MonicGauss.per-monic`, deg f = Σ_{π, h ≥ 1, π^h | f} deg π,
-- is multiplied by w(f) and summed over f. The monic multiples of π^h of degree n are π^h·g with g monic of
-- degree n − h·deg π (`multiples`), so the inner sum is w(π)^h · Lw (n − h·deg π). Grouping the pairs (π, h) by
-- r = h·deg π gives S_r.
-- The weight is a unital multiplicative function on monics, as for the local factors of an L-function. Sums run
-- over the coefficient-vector indices Fin (q ^ n), not over proofs.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Chapter 3 (factorisation of polynomials);
--   the identity is the logarithmic derivative of an Euler product, cf. M. Rosen, Number Theory in Function Fields,
--   GTM 210, Chapter 2.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; cong₂; subst)
  renaming (refl to refl≡; sym to sym≡; trans to trans≡)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃; Σ; _,_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _≤_; _∸_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)

module Algebra.Polynomial.MonicWeightedSum {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {q : ℕ} (to : A → Fin q) (from : Fin q → A)
  (from-to : ∀ a → from (to a) ≡ a)
  (to-from : ∀ i → to (from i) ≡ i)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣_; _∣?_) renaming (divides to ndivides)
import Data.Nat.DivMod as ℕDM
open import Data.Nat.DivMod using (_/_)
import Data.Fin.Properties as FinP
open import Algebra.Properties.Monoid.Sum ℕP.+-0-monoid using () renaming (sum to sumℕ)

open import Algebra.Polynomial.Base isField using (Poly; _≈ₚ_; _*ₚ_; const; 1#; divides; ≈-refl)
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
open import Algebra.Polynomial.MonicCount isField _≟_ inverse
open import Algebra.Polynomial.MonicFactor isField _≟_ inverse nontrivial
open Search to from from-to
open import Algebra.Polynomial.MonicMultiples isField _≟_ inverse nontrivial to from from-to to-from
  using (ind; ind-yes; ind-no; monicAt-of; monicAt-index; module Core)
open import Algebra.Polynomial.MonicPower isField _≟_ inverse nontrivial to from from-to using (pow)
open import Algebra.Polynomial.MonicIrreducible isField _≟_ inverse nontrivial to from from-to to-from
  using (pow-monic)
open import Algebra.Polynomial.MonicDivisorSum isField _≟_ inverse nontrivial to from from-to to-from using (irrI)
open import Algebra.Polynomial.MonicGauss isField _≟_ inverse nontrivial to from from-to to-from
  using (Wd; wt; per-monic; not-divides-high; ind-zero)

module Weighted {c ℓ} (R : CommutativeRing c ℓ) (w : Poly → CommutativeRing.Carrier R)
  (w-cong : ∀ {f g} → f ≈ₚ g → CommutativeRing._≈_ R (w f) (w g))
  (w-one : CommutativeRing._≈_ R (w (const 1#)) (CommutativeRing.1# R))
  (w-* : ∀ {g h k m} → MonicOf g k → MonicOf h m →
         CommutativeRing._≈_ R (w (g *ₚ h)) (CommutativeRing._*_ R (w g) (w h)))
  where

  open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; refl; sym; trans; setoid; +-cong; *-cong; +-identityˡ;
    +-identityʳ; *-identityˡ; zeroˡ; zeroʳ; +-commutativeMonoid; semiring; *-congˡ; *-congʳ; *-assoc; *-comm;
    +-congˡ; +-congʳ)
    renaming (1# to 1ᴿ)
  open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum; ∑-comm; sum-cong-≋)
  open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid R) using (_×_; ×-congˡ; ×-congʳ; ×-homo-0; ×-homo-1; ×-assocˡ)
  open import Algebra.Properties.Semiring.Mult semiring using (×-assoc-*)
  open import Algebra.FinSumSupport (CommutativeRing.+-monoid R) using (sum-single; sum-zeros)
  open import Algebra.ScaledSum +-commutativeMonoid
  open import Relation.Binary.Reasoning.Setoid setoid

  -- The total weight of the monic polynomials of degree n.
  Lw : ℕ → Carrier
  Lw n = sum (λ (f : Fin (q ^ n)) → w (monicAt n f))

  -- The weight of π^j.
  pw : Carrier → ℕ → Carrier
  pw x zero = 1ᴿ
  pw x (suc j) = x * pw x j

  w-pow : ∀ {P d} → MonicOf P d → ∀ j → w (pow P j) ≈ pw (w P) j
  w-pow M zero = w-one
  w-pow M (suc j) = trans (w-* M (pow-monic M j)) (*-congˡ (w-pow M j))

  ----------------------------------------------------------------------
  -- The weighted sum over the monic multiples of g of degree k + m is w(g)·Lw m.

  module Multiples {g k} (G : MonicOf g k) (m : ℕ) where
    open Core G m

    step : ∀ i → ind (MF.divides? g (monicAt (k ℕ.+ m) i) (monic-degree G)) ≡ sumℕ (λ h → ind (φ h FinP.≟ i))
    step i with MF.divides? g (monicAt (k ℕ.+ m) i) (monic-degree G)
    ... | yes (divides H eq) = step-yes i H eq
    ... | no ¬d = sym≡ (step-no i ¬d)

    -- The monic polynomial of index φ h is g·h.
    w-φ : ∀ h → w (monicAt (k ℕ.+ m) (φ h)) ≈ w g * w (monicAt m h)
    w-φ h = trans (w-cong (monicAt-index (k ℕ.+ m) (monic-* G (monicAt-of m h)))) (w-* G (monicAt-of m h))

    -- Fixing h, exactly one i has φ h = i.
    pick : ∀ h (x : Fin (q ^ (k ℕ.+ m)) → Carrier) →
      sum (λ i → ind (φ h FinP.≟ i) × x i) ≈ x (φ h)
    pick h x = trans (sum-single (λ i → ind (φ h FinP.≟ i) × x i) (φ h) off)
      (trans (×-congˡ (ind-yes (φ h))) (×-homo-1 (x (φ h))))
      where
      off : ∀ j → j ≢ φ h → ind (φ h FinP.≟ j) × x j ≈ 0#
      off j ne = trans (×-congˡ (ind-no (λ e → ne (sym≡ e)))) (×-homo-0 (x j))

    multiples : sum (λ i → ind (MF.divides? g (monicAt (k ℕ.+ m) i) (monic-degree G)) × w (monicAt (k ℕ.+ m) i))
      ≈ w g * Lw m
    multiples = begin
      sum (λ i → ind (MF.divides? g (monicAt (k ℕ.+ m) i) (monic-degree G)) × w (monicAt (k ℕ.+ m) i))
        ≈⟨ sum-cong-≋ (λ i → trans (×-congˡ (step i)) (sum-× (λ h → ind (φ h FinP.≟ i)) _)) ⟩
      sum (λ i → sum (λ h → ind (φ h FinP.≟ i) × w (monicAt (k ℕ.+ m) i)))
        ≈⟨ ∑-comm (λ i h → ind (φ h FinP.≟ i) × w (monicAt (k ℕ.+ m) i)) ⟩
      sum (λ h → sum (λ i → ind (φ h FinP.≟ i) × w (monicAt (k ℕ.+ m) i)))
        ≈⟨ sum-cong-≋ (λ h → pick h (λ i → w (monicAt (k ℕ.+ m) i))) ⟩
      sum (λ h → w (monicAt (k ℕ.+ m) (φ h)))
        ≈⟨ sum-cong-≋ w-φ ⟩
      sum (λ h → w g * w (monicAt m h))
        ≈⟨ sym (*-distribˡ-sum (w g) (λ h → w (monicAt m h))) ⟩
      w g * Lw m ∎

  -- Sum over all monic multiples of degree n, for any n.
  multiples-ind : ∀ {g k} (G : MonicOf g k) n →
    sum (λ i → ind (MF.divides? g (monicAt n i) (monic-degree G)) × w (monicAt n i))
    ≈ ind (ℕP._≤?_ k n) × (w g * Lw (n ∸ k))
  multiples-ind {g} {k} G n = go (ℕP._≤?_ k n)
    where
    sumAt : ℕ → Carrier
    sumAt x = sum (λ i → ind (MF.divides? g (monicAt x i) (monic-degree G)) × w (monicAt x i))

    go : (d : Dec (k ≤ n)) → sumAt n ≈ ind d × (w g * Lw (n ∸ k))
    go (yes le) with ℕP.m≤n⇒∃[o]m+o≡n le
    ... | d , eq = subst (λ x → sumAt x ≈ 1 × (w g * Lw (x ∸ k))) eq
      (trans (subst (λ t → sumAt (k ℕ.+ d) ≈ w g * Lw t) (sym≡ (ℕP.m+n∸m≡n k d)) (Multiples.multiples G d))
             (sym (×-homo-1 _)))
    go (no ¬le) = trans (sum-zeros (λ i → ind (MF.divides? g (monicAt n i) (monic-degree G)) × w (monicAt n i))
        (λ i → trans (×-congˡ (ind-zero (MF.divides? g (monicAt n i) (monic-degree G))
                   (not-divides-high G n i (ℕP.≰⇒> ¬le)))) (×-homo-0 (w (monicAt n i)))))
      (sym (×-homo-0 (w g * Lw (n ∸ k))))

  ----------------------------------------------------------------------
  -- Pairs (π, h) grouped by the product r = h · deg π.

  -- The weight of the pair (P_{e,i}, j+1) in S_s: deg P · [P irreducible] · [(j+1)·deg P = s] · w(P)^(j+1).
  Tm : ℕ → (e : ℕ) → Fin (q ^ suc e) → ℕ → Carrier
  Tm s e i j = ((irrI e i ℕ.* suc e) ℕ.* ind (ℕP._≟_ (suc j ℕ.* suc e) s)) × pw (w (monicAt (suc e) i)) (suc j)

  -- Sums over e < N, the index i of a monic polynomial of degree e+1, and j < N.
  Σ3 : ℕ → ((e : ℕ) → Fin (q ^ suc e) → ℕ → Carrier) → Carrier
  Σ3 N F = sum (λ (e : Fin N) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (j : Fin N) → F (toℕ e) i (toℕ j))))

  -- S_s = Σ_{(π,h): h·deg π = s} deg π · w(π)^h.
  S : ℕ → Carrier
  S s = Σ3 s (Tm s)

  Σ3-cong : ∀ {N} {F G} → (∀ e i j → F e i j ≈ G e i j) → Σ3 N F ≈ Σ3 N G
  Σ3-cong {N} h = sum-cong-≋ λ (e : Fin N) → sum-cong-≋ λ i → sum-cong-≋ λ (j : Fin N) → h (toℕ e) i (toℕ j)

  Σ3-cong′ : ∀ N F G → (∀ e i j → F e i j ≈ G e i j) → Σ3 N F ≈ Σ3 N G
  Σ3-cong′ N F G = Σ3-cong {N} {F} {G}

  -- A sum over r of triple sums is a triple sum of sums over r.
  Σ3-swap : ∀ N m (F : Fin m → (e : ℕ) → Fin (q ^ suc e) → ℕ → Carrier) →
    sum (λ r → Σ3 N (F r)) ≈ Σ3 N (λ e i j → sum (λ r → F r e i j))
  Σ3-swap N m F = trans (∑-comm (λ (r : Fin m) (e : Fin N) → sum (λ i → sum (λ (j : Fin N) → F r (toℕ e) i (toℕ j)))))
    (sum-cong-≋ λ (e : Fin N) → trans (∑-comm (λ (r : Fin m) i → sum (λ (j : Fin N) → F r (toℕ e) i (toℕ j))))
      (sum-cong-≋ λ i → ∑-comm (λ (r : Fin m) (j : Fin N) → F r (toℕ e) i (toℕ j))))

  Σ3-* : ∀ N F x → Σ3 N F * x ≈ Σ3 N (λ e i j → F e i j * x)
  Σ3-* N F x = trans (*-distribʳ-sum x (λ (e : Fin N) → sum (λ i → sum (λ (j : Fin N) → F (toℕ e) i (toℕ j)))))
    (sum-cong-≋ λ (e : Fin N) → trans
      (*-distribʳ-sum x (λ i → sum (λ (j : Fin N) → F (toℕ e) i (toℕ j))))
      (sum-cong-≋ λ i → *-distribʳ-sum x (λ (j : Fin N) → F (toℕ e) i (toℕ j))))

  -- Terms with e ≥ m or j ≥ m do not contribute.
  Σ3-trunc : ∀ N m (F : (e : ℕ) → Fin (q ^ suc e) → ℕ → Carrier) → m ≤ N →
    (∀ e i j → m ≤ e → F e i j ≈ 0#) → (∀ e i j → m ≤ j → F e i j ≈ 0#) → Σ3 N F ≈ Σ3 m F
  Σ3-trunc N m F le ze zj = trans
    (sum-cong-≋ λ (e : Fin N) → sum-cong-≋ λ i → sum-trunc≤ N m (F (toℕ e) i) le (zj (toℕ e) i))
    (sum-trunc≤ N m (λ e → sum (λ i → sum (λ (j : Fin m) → F e i (toℕ j)))) le
      (λ e me → sum-zeros (λ i → sum (λ (j : Fin m) → F e i (toℕ j)))
        λ i → sum-zeros (λ (j : Fin m) → F e i (toℕ j)) λ j → ze e i (toℕ j) me))

  ----------------------------------------------------------------------
  -- Indicators of equality of naturals.

  ind-≡ : ∀ a b → a ≡ b → ind (ℕP._≟_ a b) ≡ 1
  ind-≡ a b e with ℕP._≟_ a b
  ... | yes _ = refl≡
  ... | no ne = ⊥-elim (ne e)

  ind-≢ : ∀ a b → ¬ (a ≡ b) → ind (ℕP._≟_ a b) ≡ 0
  ind-≢ a b ne with ℕP._≟_ a b
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl≡

  -- A single term survives: [m ≤ n]·H(m) = Σ_{r<n} [m = r+1]·H(r+1), for m = m′+1.
  hit : ∀ n m′ (H : ℕ → Carrier) →
    ind (ℕP._≤?_ (suc m′) n) × H (suc m′)
    ≈ sum (λ (r : Fin n) → ind (ℕP._≟_ (suc m′) (suc (toℕ r))) × H (suc (toℕ r)))
  hit n m′ H = go (ℕP._≤?_ (suc m′) n)
    where
    term : Fin n → Carrier
    term r = ind (ℕP._≟_ (suc m′) (suc (toℕ r))) × H (suc (toℕ r))

    go : (d : Dec (suc m′ ≤ n)) → ind d × H (suc m′) ≈ sum term
    go (yes le) = trans (×-homo-1 (H (suc m′))) (sym (trans (sum-single term r0 off) at-r0))
      where
      r0 : Fin n
      r0 = fromℕ< le
      e0 : toℕ r0 ≡ m′
      e0 = FinP.toℕ-fromℕ< le
      at-r0 : term r0 ≈ H (suc m′)
      at-r0 = subst (λ t → ind (ℕP._≟_ (suc m′) (suc t)) × H (suc t) ≈ H (suc m′)) (sym≡ e0)
        (trans (×-congˡ (ind-≡ (suc m′) (suc m′) refl≡)) (×-homo-1 (H (suc m′))))
      off : ∀ r → r ≢ r0 → term r ≈ 0#
      off r ne = trans (×-congˡ (ind-≢ (suc m′) (suc (toℕ r)) (λ eq → ne (FinP.toℕ-injective
        (trans≡ (sym≡ (ℕP.suc-injective eq)) (sym≡ e0)))))) (×-homo-0 (H (suc (toℕ r))))
    go (no ¬le) = trans (×-homo-0 (H (suc m′))) (sym (sum-zeros term
      (λ r → trans (×-congˡ (ind-≢ (suc m′) (suc (toℕ r)) (λ eq → ¬le (subst (λ t → t ≤ n) (sym≡ eq) (FinP.toℕ<n r)))))
        (×-homo-0 (H (suc (toℕ r)))))))

  -- Terms of S_s vanish outside the range e, j < s.
  Tm-zero : ∀ s e i j → (suc j ℕ.* suc e ≢ s) → Tm s e i j ≈ 0#
  Tm-zero s e i j ne = trans
    (×-congˡ (trans≡ (cong (λ t → (irrI e i ℕ.* suc e) ℕ.* t) (ind-≢ (suc j ℕ.* suc e) s ne))
                      (ℕP.*-zeroʳ (irrI e i ℕ.* suc e))))
    (×-homo-0 (pw (w (monicAt (suc e) i)) (suc j)))

  Tm-zero-e : ∀ s e i j → s ≤ e → Tm s e i j ≈ 0#
  Tm-zero-e s e i j le = Tm-zero s e i j λ eq →
    ℕP.<⇒≱ (ℕ.s≤s le) (subst (suc e ≤_) eq (ℕP.m≤n*m (suc e) (suc j)))

  Tm-zero-j : ∀ s e i j → s ≤ j → Tm s e i j ≈ 0#
  Tm-zero-j s e i j le = Tm-zero s e i j λ eq →
    ℕP.<⇒≱ (ℕ.s≤s le) (subst (suc j ≤_) eq (ℕP.m≤m*n (suc j) (suc e)))

  ----------------------------------------------------------------------
  -- The degree identity.

  module Degree (n : ℕ) where
    X : Fin (q ^ n) → Carrier
    X f = w (monicAt n f)

    Lr : Fin n → Carrier
    Lr r = Lw (n ∸ suc (toℕ r))

    -- Summing the contribution of the pair (P_{e,i}, j+1) over the monic polynomials of degree n.
    pair : ∀ e (i : Fin (q ^ suc e)) j →
      sum (λ (f : Fin (q ^ n)) → wt e i j (monicAt n f) × X f)
      ≈ (irrI e i ℕ.* suc e) × (ind (ℕP._≤?_ (suc j ℕ.* suc e) n)
          × (pw (w (monicAt (suc e) i)) (suc j) * Lw (n ∸ suc j ℕ.* suc e)))
    pair e i j = begin
      sum (λ f → wt e i j (monicAt n f) × X f)
        ≈⟨ sum-cong-≋ (λ f → trans
             (×-congˡ (sym≡ (ℕP.*-assoc (irrI e i) (suc e) (Wd e i j (monicAt n f)))))
             (sym (×-assocˡ (X f) (irrI e i ℕ.* suc e) (Wd e i j (monicAt n f))))) ⟩
      sum (λ f → (irrI e i ℕ.* suc e) × (Wd e i j (monicAt n f) × X f))
        ≈⟨ sym (×-sum (irrI e i ℕ.* suc e) (λ f → Wd e i j (monicAt n f) × X f)) ⟩
      (irrI e i ℕ.* suc e) × sum (λ f → Wd e i j (monicAt n f) × X f)
        ≈⟨ ×-congʳ (irrI e i ℕ.* suc e) (multiples-ind (pow-monic (monicAt-of (suc e) i) (suc j)) n) ⟩
      (irrI e i ℕ.* suc e) × (ind (ℕP._≤?_ (suc j ℕ.* suc e) n)
          × (w (pow (monicAt (suc e) i) (suc j)) * Lw (n ∸ suc j ℕ.* suc e)))
        ≈⟨ ×-congʳ (irrI e i ℕ.* suc e) (×-congʳ (ind (ℕP._≤?_ (suc j ℕ.* suc e) n)) (*-cong (w-pow (monicAt-of (suc e) i) (suc j)) refl)) ⟩
      (irrI e i ℕ.* suc e) × (ind (ℕP._≤?_ (suc j ℕ.* suc e) n)
          × (pw (w (monicAt (suc e) i)) (suc j) * Lw (n ∸ suc j ℕ.* suc e))) ∎

    -- Grouping by r = (j+1)·deg P.
    regroup : ∀ e (i : Fin (q ^ suc e)) j →
      (irrI e i ℕ.* suc e) × (ind (ℕP._≤?_ (suc j ℕ.* suc e) n)
          × (pw (w (monicAt (suc e) i)) (suc j) * Lw (n ∸ suc j ℕ.* suc e)))
      ≈ sum (λ (r : Fin n) → Tm (suc (toℕ r)) e i j * Lr r)
    regroup e i j = begin
      (irrI e i ℕ.* suc e) × (ind (ℕP._≤?_ (suc j ℕ.* suc e) n) × H (suc j ℕ.* suc e))
        ≈⟨ ×-congʳ (irrI e i ℕ.* suc e) (hit n (e ℕ.+ j ℕ.* suc e) H) ⟩
      (irrI e i ℕ.* suc e) × sum (λ (r : Fin n) → ind (ℕP._≟_ (suc j ℕ.* suc e) (suc (toℕ r))) × H (suc (toℕ r)))
        ≈⟨ ×-sum (irrI e i ℕ.* suc e) (λ (r : Fin n) → ind (ℕP._≟_ (suc j ℕ.* suc e) (suc (toℕ r))) × H (suc (toℕ r))) ⟩
      sum (λ (r : Fin n) → (irrI e i ℕ.* suc e) × (ind (ℕP._≟_ (suc j ℕ.* suc e) (suc (toℕ r))) × H (suc (toℕ r))))
        ≈⟨ sum-cong-≋ (λ (r : Fin n) → sym (trans
             (×-assoc-* ((irrI e i ℕ.* suc e) ℕ.* ind (ℕP._≟_ (suc j ℕ.* suc e) (suc (toℕ r))))
               (pw (w (monicAt (suc e) i)) (suc j)) (Lr r))
             (sym (×-assocˡ (H (suc (toℕ r))) (irrI e i ℕ.* suc e) (ind (ℕP._≟_ (suc j ℕ.* suc e) (suc (toℕ r)))))))) ⟩
      sum (λ (r : Fin n) → Tm (suc (toℕ r)) e i j * Lr r) ∎
      where
      H : ℕ → Carrier
      H s = pw (w (monicAt (suc e) i)) (suc j) * Lw (n ∸ s)

    -- n times a number is the sum of its factorisation weights.
    scale : ∀ (f : Fin (q ^ n)) →
      n × X f ≈ Σ3 n (λ e i j → wt e i j (monicAt n f) × X f)
    scale f = begin
      n × X f
        ≈⟨ ×-congˡ (sym≡ (per-monic n n ℕP.≤-refl f)) ⟩
      sumℕ (λ (e : Fin n) → sumℕ (λ (i : Fin (q ^ suc (toℕ e))) → sumℕ (λ (j : Fin n) →
          wt (toℕ e) i (toℕ j) (monicAt n f)))) × X f
        ≈⟨ sum-× (λ (e : Fin n) → sumℕ (λ (i : Fin (q ^ suc (toℕ e))) → sumℕ (λ (j : Fin n) →
            wt (toℕ e) i (toℕ j) (monicAt n f)))) (X f) ⟩
      sum (λ (e : Fin n) → sumℕ (λ (i : Fin (q ^ suc (toℕ e))) → sumℕ (λ (j : Fin n) →
          wt (toℕ e) i (toℕ j) (monicAt n f))) × X f)
        ≈⟨ sum-cong-≋ (λ (e : Fin n) → sum-× (λ (i : Fin (q ^ suc (toℕ e))) → sumℕ (λ (j : Fin n) →
            wt (toℕ e) i (toℕ j) (monicAt n f))) (X f)) ⟩
      sum (λ (e : Fin n) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sumℕ (λ (j : Fin n) →
          wt (toℕ e) i (toℕ j) (monicAt n f)) × X f))
        ≈⟨ sum-cong-≋ (λ (e : Fin n) → sum-cong-≋ (λ (i : Fin (q ^ suc (toℕ e))) →
            sum-× (λ (j : Fin n) → wt (toℕ e) i (toℕ j) (monicAt n f)) (X f))) ⟩
      Σ3 n (λ e i j → wt e i j (monicAt n f) × X f) ∎

  degree-identity : ∀ n → n × Lw n ≈ sum (λ (r : Fin n) → S (suc (toℕ r)) * Lw (n ∸ suc (toℕ r)))
  degree-identity n = begin
    n × Lw n
      ≈⟨ ×-sum n X ⟩
    sum (λ f → n × X f)
      ≈⟨ sum-cong-≋ scale ⟩
    sum (λ f → Σ3 n (λ e i j → wt e i j (monicAt n f) × X f))
      ≈⟨ Σ3-swap n (q ^ n) (λ f e i j → wt e i j (monicAt n f) × X f) ⟩
    Σ3 n (λ e i j → sum (λ f → wt e i j (monicAt n f) × X f))
      ≈⟨ Σ3-cong′ n _ _ pair ⟩
    Σ3 n (λ e i j → (irrI e i ℕ.* suc e) × (ind (ℕP._≤?_ (suc j ℕ.* suc e) n)
          × (pw (w (monicAt (suc e) i)) (suc j) * Lw (n ∸ suc j ℕ.* suc e))))
      ≈⟨ Σ3-cong′ n _ _ regroup ⟩
    Σ3 n (λ e i j → sum (λ (r : Fin n) → Tm (suc (toℕ r)) e i j * Lr r))
      ≈⟨ sym (Σ3-swap n n (λ r e i j → Tm (suc (toℕ r)) e i j * Lr r)) ⟩
    sum (λ r → Σ3 n (λ e i j → Tm (suc (toℕ r)) e i j * Lr r))
      ≈⟨ sum-cong-≋ (λ r → sym (Σ3-* n (Tm (suc (toℕ r))) (Lr r))) ⟩
    sum (λ r → Σ3 n (Tm (suc (toℕ r))) * Lr r)
      ≈⟨ sum-cong-≋ (λ r → *-congʳ (Σ3-trunc n (suc (toℕ r)) (Tm (suc (toℕ r))) (FinP.toℕ<n r)
           (Tm-zero-e (suc (toℕ r))) (Tm-zero-j (suc (toℕ r))))) ⟩
    sum (λ r → S (suc (toℕ r)) * Lr r) ∎
    where open Degree n

  ----------------------------------------------------------------------
  -- Power sums of the weighted generating polynomial L_w = Σ_{n ≤ M} Lw(n) Tⁿ.

  Lw-zero : Lw 0 ≈ 1ᴿ
  Lw-zero = trans (+-identityʳ _) (trans (w-cong ≈-refl) w-one)

  open import Polynomial.LogDerivative R using (series)
  open import Polynomial.PowerSumRecursion R using (powerSum)
  open import Polynomial.FinSum R using (sum≈sumN)
  open import Polynomial.BoundedSum R using (sumN)
  import Polynomial.LogDerivativeSeries R as LDS

  -- The degree identity with a bounded sum over ℕ in place of a sum over Fin.
  degree-identityℕ : ∀ m → suc m × Lw (suc m) ≈ sumN (suc m) (λ r → S (suc r) * Lw (m ∸ r))
  degree-identityℕ m = trans (degree-identity (suc m))
    (sum≈sumN (suc m) (λ r → S (suc r) * Lw (m ∸ r)))

  -- powerSum (L_w truncated at degree M) n = − S_n for 1 ≤ n ≤ M.
  point-identity : ∀ M m → m ℕ.< M →
    powerSum (series (suc M) Lw) (suc m) ≈ CommutativeRing.-_ R (S (suc m))
  point-identity M = LDS.powerSum-series M Lw S Lw-zero (λ m _ → degree-identityℕ m)

  ----------------------------------------------------------------------
  -- S_r in the form Σ_{π, deg π | r} deg π · w(π)^(r / deg π).

  -- One divisor: Σ_{j<r} [(j+1)(e+1) = r] · Y(j+1) = [(e+1) | r] · Y(r/(e+1)), for e < r.
  hitJ : ∀ r e (Y : ℕ → Carrier) → suc e ≤ r →
    sum (λ (j : Fin r) → ind (ℕP._≟_ (suc (toℕ j) ℕ.* suc e) r) × Y (suc (toℕ j)))
    ≈ ind (suc e ∣? r) × Y (r / suc e)
  hitJ r e Y le = go (suc e ∣? r)
    where
    term : Fin r → Carrier
    term j = ind (ℕP._≟_ (suc (toℕ j) ℕ.* suc e) r) × Y (suc (toℕ j))

    go : (d : Dec (suc e ∣ r)) → sum term ≈ ind d × Y (r / suc e)
    go (no ¬d) = trans (sum-zeros term (λ j → trans
        (×-congˡ (ind-≢ (suc (toℕ j) ℕ.* suc e) r (λ eq → ¬d (ndivides (suc (toℕ j)) (sym≡ eq)))))
        (×-homo-0 (Y (suc (toℕ j))))))
      (sym (×-homo-0 (Y (r / suc e))))
    go (yes (ndivides zero eq)) = ⊥-elim (ℕP.<⇒≢ (ℕP.<-≤-trans ℕ.z<s le) (sym≡ (trans≡ eq (ℕP.*-zeroˡ (suc e)))))
    go (yes (ndivides (suc k) eq)) = trans (sum-single term j0 off)
      (trans at-j0 (sym (trans (×-homo-1 _) (refl))))
      where
      k≤r : suc k ≤ r
      k≤r = subst (suc k ≤_) (sym≡ eq) (ℕP.m≤m*n (suc k) (suc e))
      j0 : Fin r
      j0 = fromℕ< {k} k≤r
      e0 : toℕ j0 ≡ k
      e0 = FinP.toℕ-fromℕ< k≤r
      q0 : r / suc e ≡ suc k
      q0 = subst (λ t → t / suc e ≡ suc k) (sym≡ eq) (ℕDM.m*n/n≡m (suc k) (suc e))
      at-j0 : term j0 ≈ Y (r / suc e)
      at-j0 = subst (λ t → ind (ℕP._≟_ (suc t ℕ.* suc e) r) × Y (suc t) ≈ Y (r / suc e)) (sym≡ e0)
        (trans (×-congˡ (ind-≡ (suc k ℕ.* suc e) r (sym≡ eq)))
          (trans (×-homo-1 (Y (suc k))) (subst (λ t → Y (suc k) ≈ Y t) (sym≡ q0) refl)))
      off : ∀ j → j ≢ j0 → term j ≈ 0#
      off j ne = trans (×-congˡ (ind-≢ (suc (toℕ j) ℕ.* suc e) r (λ eq′ → ne (FinP.toℕ-injective
          (trans≡ (ℕP.suc-injective (ℕP.*-cancelʳ-≡ (suc (toℕ j)) (suc k) (suc e) (trans≡ eq′ eq))) (sym≡ e0))))))
        (×-homo-0 (Y (suc (toℕ j))))

  -- S r summed over the irreducibles whose degree divides r.
  Sdiv : ℕ → Carrier
  Sdiv r = sum (λ (e : Fin r) → sum (λ (i : Fin (q ^ suc (toℕ e))) →
    (irrI (toℕ e) i ℕ.* suc (toℕ e)) × (ind (suc (toℕ e) ∣? r) × pw (w (monicAt (suc (toℕ e)) i)) (r / suc (toℕ e)))))

  S-divisor : ∀ r → S r ≈ Sdiv r
  S-divisor r = sum-cong-≋ λ (e : Fin r) → sum-cong-≋ λ i → trans
    (sum-cong-≋ (λ (j : Fin r) → sym (×-assocˡ (pw (w (monicAt (suc (toℕ e)) i)) (suc (toℕ j)))
      (irrI (toℕ e) i ℕ.* suc (toℕ e)) (ind (ℕP._≟_ (suc (toℕ j) ℕ.* suc (toℕ e)) r)))))
    (trans (sym (×-sum (irrI (toℕ e) i ℕ.* suc (toℕ e)) (λ (j : Fin r) →
        ind (ℕP._≟_ (suc (toℕ j) ℕ.* suc (toℕ e)) r) × pw (w (monicAt (suc (toℕ e)) i)) (suc (toℕ j)))))
      (×-congʳ (irrI (toℕ e) i ℕ.* suc (toℕ e)) (hitJ r (toℕ e) (pw (w (monicAt (suc (toℕ e)) i)))
        (FinP.toℕ<n e))))
