{-# OPTIONS --safe --without-K #-}
-- Monic polynomials of degree n over a finite field are counted by q^n.
--
-- A monic polynomial of degree n is f with coeff f n ≡ 1 and coeff f k ≡ 0
-- for k > n (`MonicOf f n`). Its representative is the vector of its n lower
-- coefficients, `rep`, and f ≈ₚ monic (rep f) (`represent`), where
-- `monic g = g₀ + … + g_{n−1}X^{n−1} + X^n` (Algebra.Polynomial.Euclid).
--
--   * `unique-rep`: monic g ≈ₚ monic h forces g ≡ h. So ≈ₚ-classes of monic
--     polynomials of degree n correspond to Vec A n.
--   * With a bijection A ≅ Fin q, `index` maps the class of a monic f of
--     degree n to Fin (q ^ n) (through `Algebra.VecCount`). `index-respects`,
--     `index-injective` and `index-surjective` say that this map is a
--     bijection between the classes and Fin (q ^ n). Hence there are q^n
--     monic polynomials of degree n.
--
-- Only the field structure of Algebra.Polynomial.Euclid is used; invertibility
-- of nonzero elements is not needed for counting.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, Encyclopedia of
--   Mathematics 20, 2nd ed., Cambridge University Press, 1997, Chapter 3
--   (monic polynomials over F_q and their factorisation).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.MonicCount {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Euclid isField _≟_ inverse
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as ℕP
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Data.Vec.Base as Vec
open import Data.Vec.Base using (Vec)
import Algebra.VecCount as VC
open import Data.Fin.Base using (Fin)

------------------------------------------------------------------------
-- Monic polynomials of degree n.

record MonicOf (f : Poly) (n : ℕ) : Set where
  constructor monic-of-degree
  field
    top : coeff f n ≡ 1#
    above : ∀ k → n ℕ.< k → coeff f k ≡ 0#
open MonicOf public

-- The coefficients of monic g: the top one is 1 and the ones above are 0.
monic-top-coeff : ∀ {n} (g : Vec A n) → coeff (monic g) n ≡ 1#
monic-top-coeff Vec.[] = refl
monic-top-coeff (x Vec.∷ xs) = monic-top-coeff xs

monic-above-coeff : ∀ {n} (g : Vec A n) k → n ℕ.< k → coeff (monic g) k ≡ 0#
monic-above-coeff Vec.[] (suc k) _ = refl
monic-above-coeff (x Vec.∷ xs) (suc k) (ℕ.s≤s lt) = monic-above-coeff xs k lt

monic-of : ∀ {n} (g : Vec A n) → MonicOf (monic g) n
monic-of g = monic-of-degree (monic-top-coeff g) (monic-above-coeff g)

------------------------------------------------------------------------
-- The representative of a monic polynomial.

-- Equal coefficient functions give equal vectors.
lowVec-cong : ∀ d (F G : ℕ → A) → (∀ k → F k ≡ G k) → lowVec d F ≡ lowVec d G
lowVec-cong zero F G e = refl
lowVec-cong (suc d) F G e = cong₂ Vec._∷_ (e zero) (lowVec-cong d (λ k → F (suc k)) (λ k → G (suc k)) (λ k → e (suc k)))

-- The lower coefficients of monic g are g.
lowVec-coeff : ∀ {n} (g : Vec A n) → lowVec n (λ k → coeff (monic g) k) ≡ g
lowVec-coeff Vec.[] = refl
lowVec-coeff (x Vec.∷ xs) = cong (x Vec.∷_) (lowVec-coeff xs)

-- The representative: the n lower coefficients of f.
rep : ∀ {f n} → MonicOf f n → Vec A n
rep {f} {n} _ = lowVec n (coeff f)

-- A monic polynomial of degree n is the monic polynomial of its representative.
represent : ∀ {f n} (M : MonicOf f n) → f ≈ₚ monic (rep {f} {n} M)
represent {f} {n} M = coeffs (agree (top M) (above M))
  where
  agree : coeff f n ≡ 1# → (∀ k → n ℕ.< k → coeff f k ≡ 0#) →
    ∀ k → coeff f k ≡ coeff (monic (lowVec n (coeff f))) k
  agree top above k with ℕP.<-cmp k n
  ... | tri< lt _ _ = sym (monic-below n (coeff f) k lt)
  ... | tri≈ _ refl _ = trans top (sym (monic-top n (coeff f)))
  ... | tri> _ _ gt = trans (above k gt) (sym (monic-above n (coeff f) k gt))

-- Monic polynomials with equal representatives are equal, and conversely.
unique-rep : ∀ {n} (g h : Vec A n) → monic g ≈ₚ monic h → g ≡ h
unique-rep g h e = trans (sym (lowVec-coeff g))
  (trans (lowVec-cong _ (λ k → coeff (monic g) k) (λ k → coeff (monic h) k) (at e))
         (lowVec-coeff h))

-- Equal classes have equal representatives.
rep-respects : ∀ {f g n} (M : MonicOf f n) (N : MonicOf g n) → f ≈ₚ g → rep {f} {n} M ≡ rep {g} {n} N
rep-respects M N e = unique-rep _ _ (≈-trans (≈-sym (represent M)) (≈-trans e (represent N)))

-- Every vector is the representative of a monic polynomial.
rep-surjective : ∀ {n} (v : Vec A n) → Σ Poly λ f → Σ (MonicOf f n) λ M → rep {f} {n} M ≡ v
rep-surjective v = monic v , monic-of v , lowVec-coeff v

------------------------------------------------------------------------
-- Counting: the index of a class in Fin (q ^ n).

module _ {q : ℕ} (to : A → Fin q) (from : Fin q → A)
         (from-to : ∀ a → from (to a) ≡ a) (to-from : ∀ i → to (from i) ≡ i) where

  to-vec : ∀ {n} → Vec A n → Vec (Fin q) n
  to-vec = Vec.map to

  from-vec : ∀ {n} → Vec (Fin q) n → Vec A n
  from-vec = Vec.map from

  to-from-vec : ∀ {n} (w : Vec (Fin q) n) → to-vec (from-vec w) ≡ w
  to-from-vec Vec.[] = refl
  to-from-vec (i Vec.∷ w) = cong₂ Vec._∷_ (to-from i) (to-from-vec w)

  from-to-vec : ∀ {n} (v : Vec A n) → from-vec (to-vec v) ≡ v
  from-to-vec Vec.[] = refl
  from-to-vec (a Vec.∷ v) = cong₂ Vec._∷_ (from-to a) (from-to-vec v)

  -- The index of the class of a monic polynomial of degree n.
  index : ∀ {f n} → MonicOf f n → Fin (q ^ n)
  index {f} {n} M = VC.encode (to-vec (rep {f} {n} M))

  -- Equal indices give equal representatives.
  rep-of-index : ∀ {f g n} (M : MonicOf f n) (N : MonicOf g n) → index M ≡ index N → rep {f} {n} M ≡ rep {g} {n} N
  rep-of-index {f} {g} {n} M N eq = trans (sym (from-to-vec (rep {f} {n} M))) (trans (cong from-vec vec-eq) (from-to-vec (rep {g} {n} N)))
    where
    vec-eq : to-vec (rep {f} {n} M) ≡ to-vec (rep {g} {n} N)
    vec-eq = trans (sym (VC.decode-encode (to-vec (rep {f} {n} M))))
      (trans (cong (VC.decode q _) eq) (VC.decode-encode (to-vec (rep {g} {n} N))))

  index-respects : ∀ {f g n} (M : MonicOf f n) (N : MonicOf g n) → f ≈ₚ g → index M ≡ index N
  index-respects M N e = cong (λ v → VC.encode (to-vec v)) (rep-respects M N e)

  index-injective : ∀ {f g n} (M : MonicOf f n) (N : MonicOf g n) → index M ≡ index N → f ≈ₚ g
  index-injective M N eq = ≈-trans (represent M)
    (≈-trans (≡⇒≈ (cong monic (rep-of-index M N eq))) (≈-sym (represent N)))
    where
    ≡⇒≈ : ∀ {p q} → p ≡ q → p ≈ₚ q
    ≡⇒≈ refl = ≈-refl

  index-surjective : ∀ {n} (i : Fin (q ^ n)) → Σ Poly λ f → Σ (MonicOf f n) λ M → index M ≡ i
  index-surjective {n} i = monic v , monic-of v , trans (cong (λ u → VC.encode (to-vec u)) (lowVec-coeff v))
    (trans (cong VC.encode (to-from-vec (VC.decode q n i))) (VC.encode-decode n i))
    where v = from-vec (VC.decode q n i)
