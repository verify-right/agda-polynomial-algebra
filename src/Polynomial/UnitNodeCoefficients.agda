{-# OPTIONS --safe --without-K #-}
-- Coefficients from values at unit-separated nodes (ring-generic Lagrange inversion).
--
-- Nodes θ₀,…,θ_{n−1} of a commutative ring R with θ_j − θ_i a unit for i < j (`Sep`; over F₂ only two nodes qualify, so only
-- degree ≤ 1; the hypothesis is on the nodes, not on R being a field).  The Lagrange basis L_j (`basis`) has fewer than n
-- coefficients and L_j(θ_i) = [i = j]; it exists over R by `Polynomial.UnitNodeInterpolation.interp`.  With the table
-- N_{kj} = coeff_k L_j:
--   * `coeff-extract` : for H with fewer than n coefficients, coeff_k H = Σ_j N_{kj} · H(θ_j);
--   * `N·V = I`       : `inverse-vandermonde`, Σ_j N_{kj} θ_j^m = [k = m] for m < n (N is a right inverse of V_{jm} = θ_j^m);
--   * `coeff-affine`  : for P of degree ≤ n−1 as a function of z, the coefficient of z^k in P(v + z·w) is Σ_j N_{kj} P(v + θ_j·w)
--                       (stated for any function g of z of the form `eval H`).
--   * `inverse-vandermonde`, `coeff-affine` (end of file) are proved from `coeff-extract` applied to monomials.
-- Not claimed: the char-2 "merging" Lemma 13.6 of Kopparty–Moshkovitz–Zuiddam (a different statement; see CY-3).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1 (Lagrange interpolation).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.UnitNodeCoefficients {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R using (Poly; _≈ₚ_; at; coeff; coeff-+; coeff-·; eval; eval-+; eval-·; eval-cong; _+ₚ_; _·_)
open import Polynomial.UnitNodeVanishing R using (Sep; Lt)
open import Polynomial.UnitNodeInterpolation R using (interp; Datum; nodes; Fits; Lt-+; Lt-·)
open import Polynomial.UnitNodeEvaluation R using (unique)
open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; suc; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_; length; tabulate; map)
import Data.List.Properties as LP
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Finite sums over Fin n

sumF : ∀ {n} → (Fin n → Carrier) → Carrier
sumF {ℕ.zero} a = 0#
sumF {suc n} a = a Fin.zero + sumF (λ i → a (Fin.suc i))

sumF-cong : ∀ {n} {a b : Fin n → Carrier} → (∀ i → a i ≈ b i) → sumF a ≈ sumF b
sumF-cong {ℕ.zero} e = refl
sumF-cong {suc n} e = +-cong (e Fin.zero) (sumF-cong (λ i → e (Fin.suc i)))

-- Kronecker delta.
δ : ∀ {n} → Fin n → Fin n → Carrier
δ Fin.zero Fin.zero = 1#
δ Fin.zero (Fin.suc j) = 0#
δ (Fin.suc i) Fin.zero = 0#
δ (Fin.suc i) (Fin.suc j) = δ i j

sumF-zero : ∀ {n} (a : Fin n → Carrier) → (∀ i → a i ≈ 0#) → sumF a ≈ 0#
sumF-zero {ℕ.zero} a z = refl
sumF-zero {suc n} a z = trans (+-cong (z Fin.zero) (sumF-zero (λ i → a (Fin.suc i)) (λ i → z (Fin.suc i)))) (+-identityˡ 0#)

sumF-δ : ∀ {n} (a : Fin n → Carrier) (i : Fin n) → sumF (λ j → a j * δ i j) ≈ a i
sumF-δ {suc n} a Fin.zero = trans (+-cong (*-identityʳ _) (sumF-zero (λ j → a (Fin.suc j) * δ Fin.zero (Fin.suc j)) (λ j → zeroʳ _))) (+-identityʳ _)
sumF-δ {suc n} a (Fin.suc i) = trans (+-cong (zeroʳ _) (sumF-δ (λ j → a (Fin.suc j)) i)) (+-identityˡ _)

------------------------------------------------------------------------
-- Polynomial sums

sumP : ∀ {n} → (Fin n → Poly) → Poly
sumP {ℕ.zero} f = []
sumP {suc n} f = f Fin.zero +ₚ sumP (λ i → f (Fin.suc i))

eval-sumP : ∀ {n} (f : Fin n → Poly) x → eval (sumP f) x ≈ sumF (λ j → eval (f j) x)
eval-sumP {ℕ.zero} f x = refl
eval-sumP {suc n} f x = trans (eval-+ (f Fin.zero) (sumP (λ i → f (Fin.suc i))) x) (+-cong refl (eval-sumP (λ i → f (Fin.suc i)) x))

coeff-sumP : ∀ {n} (f : Fin n → Poly) k → coeff (sumP f) k ≈ sumF (λ j → coeff (f j) k)
coeff-sumP {ℕ.zero} f k = refl
coeff-sumP {suc n} f k = trans (coeff-+ (f Fin.zero) (sumP (λ i → f (Fin.suc i))) k) (+-cong refl (coeff-sumP (λ i → f (Fin.suc i)) k))

Lt-sumP : ∀ {n m} (f : Fin n → Poly) → (∀ j → Lt m (f j)) → Lt m (sumP f)
Lt-sumP {ℕ.zero} f lt i _ = refl
Lt-sumP {suc n} {m} f lt = Lt-+ {p = f Fin.zero} {q = sumP (λ i → f (Fin.suc i))} (lt Fin.zero) (Lt-sumP (λ i → f (Fin.suc i)) (λ j → lt (Fin.suc j)))

------------------------------------------------------------------------
-- Lagrange basis and coefficient extraction

module _ {n : ℕ} (θ : Fin n → Carrier) (sep : Sep (tabulate θ)) where

  ds : (Fin n → Carrier) → List Datum
  ds y = tabulate (λ i → θ i , y i)

  sep-ds : ∀ y → Sep (nodes (ds y))
  sep-ds y = ≡.subst Sep (≡.sym (LP.map-tabulate (λ i → θ i , y i) proj₁)) sep

  len : ∀ y → length (ds y) ≡.≡ n
  len y = LP.length-tabulate (λ i → θ i , y i)

  -- The polynomial with fewer than n coefficients taking the prescribed values at the nodes.
  interpF : ∀ y → Σ Poly λ P → Lt n P × (∀ i → eval P (θ i) ≈ y i)
  interpF y with interp (ds y) (sep-ds y)
  ... | P , lt , fit = P , ≡.subst (λ m → Lt m P) (len y) lt , AllP.tabulate⁻ fit

  basis : Fin n → Poly
  basis j = proj₁ (interpF (λ i → δ i j))

  -- The coefficient table N_{kj} = coeff_k L_j.
  N : ℕ → Fin n → Carrier
  N k j = coeff (basis j) k

  basis-Lt : ∀ j → Lt n (basis j)
  basis-Lt j = proj₁ (proj₂ (interpF (λ i → δ i j)))

  basis-eval : ∀ i j → eval (basis j) (θ i) ≈ δ i j
  basis-eval i j = proj₂ (proj₂ (interpF (λ i → δ i j))) i

  -- Σ_j H(θ_j)·L_j reproduces H.
  reconstruct : ∀ H → Lt n H → H ≈ₚ sumP (λ j → eval H (θ j) · basis j)
  reconstruct H lH = unique (ds y) (sep-ds y) H P (≡.subst (λ m → Lt m H) (≡.sym (len y)) lH)
      (≡.subst (λ m → Lt m P) (≡.sym (len y)) lP) (AllP.tabulate⁺ (λ i → refl)) (AllP.tabulate⁺ fitP)
    where
    y = λ i → eval H (θ i)
    P = sumP (λ j → y j · basis j)
    lP : Lt n P
    lP = Lt-sumP (λ j → y j · basis j) (λ j → Lt-· (y j) {basis j} (basis-Lt j))
    fitP : ∀ i → eval P (θ i) ≈ y i
    fitP i = trans (eval-sumP (λ j → y j · basis j) (θ i))
      (trans (sumF-cong (λ j → trans (eval-· (y j) (basis j) (θ i)) (*-cong refl (basis-eval i j)))) (sumF-δ y i))

  -- coeff_k H = Σ_j N_{kj} · H(θ_j).
  coeff-extract : ∀ H → Lt n H → ∀ k → coeff H k ≈ sumF (λ j → N k j * eval H (θ j))
  coeff-extract H lH k = trans (at (reconstruct H lH) k)
    (trans (coeff-sumP (λ j → eval H (θ j) · basis j) k)
           (sumF-cong (λ j → trans (coeff-· (eval H (θ j)) (basis j) k) (*-comm _ _))))

------------------------------------------------------------------------
-- N·V = I and the affine corollary

-- Powers and monomials.
pow : Carrier → ℕ → Carrier
pow x ℕ.zero = 1#
pow x (suc m) = x * pow x m

mono : ℕ → Poly
mono ℕ.zero = 1# ∷ []
mono (suc m) = 0# ∷ mono m

eval-mono : ∀ m x → eval (mono m) x ≈ pow x m
eval-mono ℕ.zero x = trans (+-cong refl (zeroʳ x)) (+-identityʳ 1#)
eval-mono (suc m) x = trans (+-identityˡ _) (*-cong refl (eval-mono m x))

-- Kronecker delta on ℕ.
δℕ : ℕ → ℕ → Carrier
δℕ ℕ.zero ℕ.zero = 1#
δℕ ℕ.zero (suc m) = 0#
δℕ (suc k) ℕ.zero = 0#
δℕ (suc k) (suc m) = δℕ k m

coeff-mono : ∀ m k → coeff (mono m) k ≈ δℕ k m
coeff-mono ℕ.zero ℕ.zero = refl
coeff-mono ℕ.zero (suc k) = refl
coeff-mono (suc m) ℕ.zero = refl
coeff-mono (suc m) (suc k) = coeff-mono m k

Lt-mono : ∀ {m n} → m ℕ.< n → Lt n (mono m)
Lt-mono {m} {n} m<n i n≤i = trans (coeff-mono m i) (δℕ-far m i (NP.≤-trans m<n n≤i))
  where
  δℕ-far : ∀ m i → m ℕ.< i → δℕ i m ≈ 0#
  δℕ-far m ℕ.zero ()
  δℕ-far ℕ.zero (suc i) _ = refl
  δℕ-far (suc m) (suc i) (ℕ.s≤s p) = δℕ-far m i p

module _ {n : ℕ} (θ : Fin n → Carrier) (sep : Sep (tabulate θ)) where

  -- N·V = I: Σ_j N_{kj} θ_j^m = [k = m] for m < n.
  inverse-vandermonde : ∀ m → m ℕ.< n → ∀ k → sumF (λ j → N θ sep k j * pow (θ j) m) ≈ δℕ k m
  inverse-vandermonde m m<n k = trans
    (sumF-cong (λ j → *-cong refl (sym (eval-mono m (θ j)))))
    (trans (sym (coeff-extract θ sep (mono m) (Lt-mono m<n) k)) (coeff-mono m k))

  -- Affine corollary: if g agrees with a polynomial H with fewer than n coefficients (for instance
  -- g z = P(v + z·w) for P of degree < n), then coeff_k H = Σ_j N_{kj} g(θ_j).
  coeff-affine : ∀ H → Lt n H → (g : Carrier → Carrier) → (∀ z → eval H z ≈ g z) →
                 ∀ k → coeff H k ≈ sumF (λ j → N θ sep k j * g (θ j))
  coeff-affine H lH g e k = trans (coeff-extract θ sep H lH k) (sumF-cong (λ j → *-cong refl (e (θ j))))
