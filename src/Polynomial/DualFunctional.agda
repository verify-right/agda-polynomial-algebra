{-# OPTIONS --safe --without-K #-}
-- Linear functionals on polynomials of degree < d, and the dual of the code of polynomials of degree < k.
-- Setting: d = m + 1, k ≤ d, t = d − k. Φ is a linear functional with Φ P = coeff P m whenever deg P < d (the top-coefficient
-- functional). Ψ is a linear functional vanishing on polynomials of degree < k.
-- Theorem `dual-representation`: there is g with deg g < t and Ψ P = Φ (P g) for every P with deg P < d.
-- Over any commutative ring. This is the equality half of Theorem 5.6 of Camps Moreno et al., "Duals of multiplicity codes"
-- (Des. Codes Cryptogr. 94:81 (2026)) in the form: a functional orthogonal to degree < k is the Φ-pairing with some g.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.DualFunctional {κ ℓ} (R : CommutativeRing κ ℓ) where

open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (pow)
open import Polynomial.BoundedSum R using (sumN; sumN-cong; sumN-zero; sumN-single)
open import Polynomial.MonicBasisExpansion R using (lincomb; lincomb-cong; coeff-lincomb)
open import Polynomial.MonomialExpansion R using (kron; kron-refl; kron-neq; kron-off; coeff-pow-X; coeff-lincomb)
open import Polynomial.UnitNodeVanishing R using (Lt)
import Polynomial.AntiTriangularSolve R as ATS
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Level
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Nullary using (Dec; yes; no)
open CommutativeRing R using (Carrier; _+_; _*_; 0#; 1#; _≈_; refl; sym; trans; zeroʳ; zeroˡ)
  renaming (+-cong to +ᴿ-cong; *-cong to *ᴿ-cong)

-- Polynomial identities.
*-lincomb : ∀ n (c : ℕ → Carrier) (b : ℕ → Poly) P → P *ₚ lincomb n c b ≈ₚ lincomb n c (λ j → P *ₚ b j)
*-lincomb zero c b P = *-zeroʳ P
*-lincomb (suc n) c b P = ≈-trans (*-distribˡ P (lincomb n c b) (c n · b n)) (+-cong (*-lincomb n c b P) (*-· P (c n) (b n)))

pow-+ : ∀ e j → pow X e *ₚ pow X j ≈ₚ pow X (e ℕ.+ j)
pow-+ zero j = *-identityˡ (pow X j)
pow-+ (suc e) j = ≈-trans (*-assoc X (pow X e) (pow X j)) (*-congʳ X (pow-+ e j))

-- A polynomial of degree < d is the combination of the monomials with its own coefficients.
monomial-expansion-of : ∀ d P → Lt d P → P ≈ₚ lincomb d (λ e → coeff P e) (λ e → pow X e)
monomial-expansion-of d P lt = coeffs λ j → trans (sym (go j (j NP.<? d))) (sym (coeff-lincomb d (λ e → coeff P e) (λ e → pow X e) j))
  where
  terms : ∀ j e → coeff P e * coeff (pow X e) j ≈ coeff P e * kron e j
  terms j e = *ᴿ-cong refl (coeff-pow-X e j)
  go : ∀ j → Dec (j < d) → sumN d (λ e → coeff P e * coeff (pow X e) j) ≈ coeff P j
  go j (yes j<d) = trans (sumN-cong d (λ e _ → terms j e))
    (trans (sumN-single d (λ e → coeff P e * kron e j) j j<d (λ e _ ne → trans (*ᴿ-cong refl (kron-neq e j ne)) (zeroʳ _)))
      (trans (*ᴿ-cong refl (kron-refl j)) (CommutativeRing.*-identityʳ R _)))
  go j (no ¬j<d) = trans (sumN-cong d (λ e e<d → terms j e))
    (trans (sumN-zero d _ (λ e e<d → trans (*ᴿ-cong refl (kron-neq e j (λ eq → ¬j<d (≡.subst (_< d) eq e<d)))) (zeroʳ _)))
      (sym (lt j (NP.≮⇒≥ ¬j<d))))

record Linear (F : Poly → Carrier) : Set (κ Level.⊔ ℓ) where
  field
    cong : ∀ {P Q} → P ≈ₚ Q → F P ≈ F Q
    lin : ∀ n c b → F (lincomb n c b) ≈ sumN n (λ j → c j * F (b j))

module _ (Φ Ψ : Poly → Carrier) (LΦ : Linear Φ) (LΨ : Linear Ψ) (m k t : ℕ) (kt : k ℕ.+ t ≡.≡ suc m)
  (TOP : ∀ P → Lt (suc m) P → Φ P ≈ coeff P m) (Ψ0 : ∀ P → Lt k P → Ψ P ≈ 0#) where

  private
    module F = Linear LΦ
    module G = Linear LΨ

  Lt-mono : ∀ {a b P} → a ≤ b → Lt a P → Lt b P
  Lt-mono a≤b lt i b≤i = lt i (NP.≤-trans a≤b b≤i)

  Lt-pow : ∀ n → Lt (suc n) (pow X n)
  Lt-pow n i sn≤i = trans (coeff-pow-X n i) (kron-off n i sn≤i)

  μ : ℕ → Carrier
  μ n = Φ (pow X n)

  y : ℕ → Carrier
  y e = Ψ (pow X e)

  μ0 : ∀ n → n < m → μ n ≈ 0#
  μ0 n n<m = trans (TOP (pow X n) (Lt-mono {suc n} {suc m} {pow X n} (ℕ.s≤s (NP.<⇒≤ n<m)) (Lt-pow n)))
    (trans (coeff-pow-X n m) (kron-off n m n<m))

  μ1 : μ m ≈ 1#
  μ1 = trans (TOP (pow X m) (Lt-pow m)) (trans (coeff-pow-X m m) (kron-refl m))

  y0 : ∀ e → e < k → y e ≈ 0#
  y0 e e<k = Ψ0 (pow X e) (Lt-mono {suc e} {k} {pow X e} e<k (Lt-pow e))

  gc : ℕ → Carrier
  gc = proj₁ (ATS.solve μ y k t m kt μ0 μ1)

  gc-eq : ∀ e → k ≤ e → e < k ℕ.+ t → sumN t (λ j → gc j * μ (e ℕ.+ j)) ≈ y e
  gc-eq = proj₂ (ATS.solve μ y k t m kt μ0 μ1)

  g : Poly
  g = lincomb t gc (λ j → pow X j)

  g-Lt : Lt t g
  g-Lt j t≤j = trans (coeff-lincomb t gc (λ i → pow X i) j)
    (sumN-zero t _ (λ i i<t → trans (*ᴿ-cong refl (trans (coeff-pow-X i j) (kron-neq i j (λ eq → NP.<⇒≱ i<t (≡.subst (t ≤_) (≡.sym eq) t≤j))))) (zeroʳ _)))

  -- Φ (X^e · g) in terms of μ.
  Φ-shift : ∀ e → Φ (g *ₚ pow X e) ≈ sumN t (λ j → gc j * μ (e ℕ.+ j))
  Φ-shift e = trans (F.cong (≈-trans (*-comm g (pow X e)) (*-lincomb t gc (λ j → pow X j) (pow X e))))
    (trans (F.lin t gc (λ j → pow X e *ₚ pow X j)) (sumN-cong t (λ j _ → *ᴿ-cong refl (F.cong (pow-+ e j)))))

  Ψ-shift : ∀ e → e < suc m → Ψ (pow X e) ≈ Φ (g *ₚ pow X e)
  Ψ-shift e e<d = by (k NP.≤? e)
    where
    by : Dec (k ≤ e) → _
    by (yes k≤e) = trans (sym (gc-eq e k≤e (≡.subst (e <_) (≡.sym kt) e<d))) (sym (Φ-shift e))
    by (no ¬k≤e) = trans (y0 e (NP.≰⇒> ¬k≤e)) (trans (sym (sumN-zero t _ term)) (sym (Φ-shift e)))
      where
      term : ∀ j → j < t → gc j * μ (e ℕ.+ j) ≈ 0#
      term j j<t = trans (*ᴿ-cong refl (μ0 (e ℕ.+ j) (ej<m j<t))) (zeroʳ _)
        where
        ej<m : j < t → e ℕ.+ j < m
        ej<m j<t = ℕ.s≤s⁻¹ (NP.≤-trans (NP.≤-reflexive (≡.sym eq)) (NP.≤-trans (NP.+-mono-≤ (NP.≰⇒> ¬k≤e) j<t) (NP.≤-reflexive kt)))
          where eq : suc e ℕ.+ suc j ≡.≡ suc (suc (e ℕ.+ j))
                eq = ≡.cong suc (NP.+-suc e j)

  -- The dual representation.
  dual-representation : ∀ P → Lt (suc m) P → Ψ P ≈ Φ (g *ₚ P)
  dual-representation P lt = trans (G.cong (monomial-expansion-of (suc m) P lt))
    (trans (G.lin (suc m) c (λ e → pow X e))
      (trans (sumN-cong (suc m) (λ e e<d → *ᴿ-cong refl (Ψ-shift e e<d)))
        (trans (sym (F.lin (suc m) c (λ e → g *ₚ pow X e)))
          (F.cong (≈-sym (≈-trans (*-congʳ g (monomial-expansion-of (suc m) P lt)) (*-lincomb (suc m) c (λ e → pow X e) g)))))))
    where c = λ e → coeff P e
