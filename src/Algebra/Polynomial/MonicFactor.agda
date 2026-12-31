{-# OPTIONS --safe --without-K #-}
-- Every monic polynomial over a finite field is a product of monic irreducible
-- polynomials (existence of the factorisation).
--
-- Field: F with q elements, given by `to : A → Fin q` and `from : Fin q → A`
-- (module `Search`). A monic polynomial of degree n is `MonicOf f n`
-- (Algebra.Polynomial.MonicCount); irreducibility is `MF.Irreducible f k`
-- for degree suc k (Algebra.Polynomial.MonogenicField).
--
-- Main results (module `Search`):
--   * `factor : MonicOf f m → Σ (List MonicIrr) (λ fs → f ≈ₚ prodL fs)`.
--   * `irr-or-witness`: a monic polynomial of degree suc k is irreducible or has
--     a monic divisor of degree δ with 1 ≤ δ ≤ k. This is decided by a finite
--     search over Fin (q ^ δ) (`reducer?`), since every monic polynomial of
--     degree δ is `monicAt δ i` for some i (`every`).
--   * `Search.perm : prodL fs ≈ₚ prodL gs → fs ↭ gs` (uniqueness; ↭ is the permutation
--     relation of the standard library, on monic irreducibles compared by ≈ₚ).
--   * `top-*`: the leading coefficient of a product is the product of the
--     leading coefficients, so monic · monic is monic (`monic-*`).
--
-- Proof idea: strong induction on the degree. A reducible monic f = h·g
-- with monic g, h of smaller degree (`quot-degree`, `witness-of`) is split,
-- and the factors are concatenated (`prodL-++`).
-- Uniqueness (`Search.perm`): two factorisations of ≈ₚ-equal polynomials are
-- permutations of each other (equality of multisets of monic irreducibles).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, Encyclopedia of
--   Mathematics 20, 2nd ed., Cambridge University Press, 1997, Chapter 3
--   (irreducible polynomials over F_q);
--   Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1
--   (unique factorisation in a Euclidean domain).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.MonicFactor {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (zeroʳ; zeroˡ; +-identityˡ; +-identityʳ) renaming (*-identityˡ to *-1ˡ; *-identityʳ to *-1ʳ)
import Algebra.Polynomial.Degree isField _≟_ as Deg
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
import Algebra.Polynomial.Euclid isField _≟_ inverse as E
open import Algebra.Polynomial.MonicCount isField _≟_ inverse
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n; _^_)
open import Data.List.Base using (List; _++_)
import Data.List.Relation.Binary.Permutation.Setoid as PS
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PSP
import Data.List.Relation.Binary.Equality.Setoid as EqS
open import Relation.Binary.Bundles using (Setoid)
open import Agda.Primitive using (lzero)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (any?)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (subst)
import Data.Vec.Base as Vec
open import Data.Vec.Base using (Vec)
import Algebra.VecCount as VC
open import Data.List.Base using ([]; _∷_)

------------------------------------------------------------------------
-- Leading coefficients and products.

-- Leading coefficient of a product: the leading coefficients multiply.
top-* : ∀ {p q d e} → Degree p d → Degree q e → coeff (p *ₚ q) (d ℕ.+ e) ≡ coeff p d * coeff q e
top-* {[]} D E = ⊥-elim (leading D refl)
top-* {a ∷ p} {q} {zero} {e} D E = trans (coeff-*-cons a p q e)
  (trans (cong (λ v → a * coeff q e + v) (zs e)) (+-identityʳ (a * coeff q e)))
  where
  zs : ∀ n → coeff (0# ∷ p *ₚ q) n ≡ 0#
  zs zero = refl
  zs (suc n) = at (zero-* q (constant-degree D)) n
top-* {a ∷ p} {q} {suc d} {e} D E = trans (coeff-*-cons a p q (suc (d ℕ.+ e)))
  (trans (cong₂ _+_ (trans (cong (a *_) (above E (suc (d ℕ.+ e)) (s≤s (ℕP.m≤n+m e d)))) (zeroʳ a))
                    (top-* (unshift D) E))
         (+-identityˡ _))


------------------------------------------------------------------------
-- Degrees of monic polynomials and of their products and divisors.

-- A monic polynomial has a degree, because 1 ≠ 0.
monic-degree : ∀ {p d} → MonicOf p d → Degree p d
monic-degree {p} {d} M = degree-at (λ z → nontrivial (trans (sym (MonicOf.top M)) z)) (MonicOf.above M)

-- Product of monic polynomials is monic.
monic-* : ∀ {p q d e} → MonicOf p d → MonicOf q e → MonicOf (p *ₚ q) (d ℕ.+ e)
monic-* {p} {q} {d} {e} M N = monic-of-degree
  (trans (top-* D E) (trans (cong₂ _*_ (MonicOf.top M) (MonicOf.top N)) (*-1ˡ 1#)))
  (Degree.above (Deg.Domain.degree-* MF.integral D E))
  where
  D = monic-degree M
  E = monic-degree N

-- If f ≈ h·g with f of degree m and g of degree e, then h has some degree j with j + e = m.
quot-degree : ∀ {f h g m e} → f ≈ₚ h *ₚ g → Degree f m → Degree g e →
  Σ ℕ (λ j → Degree h j × (j ℕ.+ e ≡ m))
quot-degree {f} {h} {g} {m} {e} eq F G with view h
... | zero-poly z = ⊥-elim (degree-nonzero F (≈-trans eq (zero-* g z)))
... | degree j J _ = j , J , degree-unique (degree-cong (≈-sym eq) (Deg.Domain.degree-* MF.integral J G)) F

-- A divisor g of degree e divides f through a monic polynomial of degree e,
-- namely the monic associate of g (Algebra.Polynomial.Euclid.Normal).
divisor-monic : ∀ {f h g e} → f ≈ₚ h *ₚ g → Degree g e →
  Σ Poly (λ m → MonicOf m e × (m ∣ f))
divisor-monic {f} {h} {g} {e} eq G = m , monic-of (E.Normal.g G) , divides (c · h) (≈-trans eq (≈-trans
  (*-congʳ h (E.Normal.b≈ G)) (≈-trans (*-· h c m) (≈-sym (·-* c h m)))))
  where
  open E.Normal G using (c; m)

------------------------------------------------------------------------
-- Deciding irreducibility by a finite search.
--
-- Fix a bijection between A and Fin q. Every monic polynomial of degree e
-- is `monicAt e i` for some i : Fin (q ^ e) (`every`), so divisibility by
-- monic polynomials of degree e is a finite search (`reducer?`).

module Search {q : ℕ} (to : A → Fin q) (from : Fin q → A)
  (from-to : ∀ a → from (to a) ≡ a) where

  vec-from-to : ∀ {n} (v : Vec A n) → Vec.map from (Vec.map to v) ≡ v
  vec-from-to Vec.[] = refl
  vec-from-to (a Vec.∷ v) = cong₂ Vec._∷_ (from-to a) (vec-from-to v)

  -- The monic polynomial of degree e with index i.
  monicAt : ∀ e → Fin (q ^ e) → Poly
  monicAt e i = E.monic (Vec.map from (VC.decode q e i))

  every : ∀ {e} (v : Vec A e) → Σ (Fin (q ^ e)) (λ i → monicAt e i ≡ E.monic v)
  every {e} v = VC.encode (Vec.map to v) , trans (cong (λ u → E.monic (Vec.map from u)) (VC.decode-encode (Vec.map to v)))
    (cong E.monic (vec-from-to v))

  reducer? : ∀ f e → Dec (Σ (Fin (q ^ e)) (λ i → monicAt e i ∣ f))
  reducer? f e = any? (λ i → MF.divides? (monicAt e i) f (monic-degree (monic-of (Vec.map from (VC.decode q e i)))))

  -- A proper divisor of degree suc δ with δ ≤ k, as an index.
  Witness : Poly → ℕ → Set
  Witness f δ = Σ (Fin (q ^ suc δ)) (λ i → monicAt (suc δ) i ∣ f)

  -- The monic associate of a divisor is one of the monicAt polynomials.
  witness-of : ∀ {f h g e} → f ≈ₚ h *ₚ g → Degree g e → Σ (Fin (q ^ e)) (λ i → monicAt e i ∣ f)
  witness-of {f} {h} {g} {e} eq G = proj₁ ev , subst (λ x → x ∣ f) (sym (proj₂ ev)) (divides (c · h) f≈)
    where
    open E.Normal G using (c)
    ev = every (E.Normal.g G)
    f≈ : f ≈ₚ (c · h) *ₚ E.monic (E.Normal.g G)
    f≈ = ≈-trans eq (≈-trans (*-congʳ h (E.Normal.b≈ G)) (≈-trans (*-· h c _) (≈-sym (·-* c h _))))

  -- Search over the degrees suc δ ≤ k.
  search : ∀ f k → Dec (Σ ℕ (λ δ → (suc δ ≤ k) × Witness f δ))
  search f zero = no (λ { (δ , () , _) })
  search f (suc k) with reducer? f (suc k)
  ... | yes w = yes (k , ℕP.≤-refl , w)
  ... | no ¬w with search f k
  ...   | yes (δ , le , w') = yes (δ , ℕP.≤-trans le (ℕP.n≤1+n k) , w')
  ...   | no ¬s = no lemma
    where
    lemma : (Σ ℕ (λ δ → (suc δ ≤ suc k) × Witness f δ)) → ⊥
    lemma (δ , le , w') with ℕP.<-cmp δ k
    ... | tri< lt _ _ = ¬s (δ , lt , w')
    ... | tri≈ _ refl _ = ¬w w'
    ... | tri> _ _ gt = ℕP.<⇒≱ gt (pred-≤ le)
      where
      pred-≤ : ∀ {m n} → suc m ≤ suc n → m ≤ n
      pred-≤ (ℕ.s≤s p) = p

  -- Dichotomy: a monic polynomial of degree suc k is irreducible or has a proper divisor.
  irreducible-of : ∀ {k f} → MonicOf f (suc k) → ¬ (Σ ℕ (λ δ → (suc δ ≤ k) × Witness f δ)) → MF.Irreducible f k
  irreducible-of {k} {f} M ¬w = record { f-degree = monic-degree M ; divisors = divisors }
    where
    divisors : ∀ {g e} → g ∣ f → Degree g e → e ≡ 0 ⊎ e ≡ suc k
    divisors {g} {zero} _ _ = inj₁ refl
    divisors {g} {suc δ} (divides h eq) G with quot-degree {f} {h} {g} {suc k} {suc δ} eq (monic-degree {f} {suc k} M) G
    ... | j , J , jδ with ℕP.<-cmp δ k
    ...   | tri< lt _ _ = ⊥-elim (¬w (δ , lt , witness-of {f} {h} {g} {suc δ} eq G))
    ...   | tri≈ _ refl _ = inj₂ refl
    ...   | tri> _ _ gt = ⊥-elim (ℕP.<⇒≱ gt (pred-≤ (subst (suc δ ≤_) jδ (ℕP.m≤n+m (suc δ) j))))
      where
      pred-≤ : ∀ {m n} → suc m ≤ suc n → m ≤ n
      pred-≤ (ℕ.s≤s p) = p

  irr-or-witness : ∀ k f → MonicOf f (suc k) → MF.Irreducible f k ⊎ Σ ℕ (λ δ → (suc δ ≤ k) × Witness f δ)
  irr-or-witness k f M with search f k
  ... | yes w = inj₂ w
  ... | no ¬w = inj₁ (irreducible-of M ¬w)

  ----------------------------------------------------------------------
  -- Existence of the factorisation into monic irreducibles.

  -- Monic irreducible factors. `factor-of I M`: P is irreducible of degree suc k and monic.
  -- (Irreducible P k means degree suc k in Algebra.Polynomial.MonogenicField.)
  data MonicIrr : Set where
    factor-of : ∀ {P k} → MF.Irreducible P k → MonicOf P (suc k) → MonicIrr

  poly-of : MonicIrr → Poly
  poly-of (factor-of {P} _ _) = P

  prodL : List MonicIrr → Poly
  prodL [] = const 1#
  prodL (x ∷ xs) = poly-of x *ₚ prodL xs

  prodL-++ : ∀ xs ys → prodL (xs ++ ys) ≈ₚ (prodL xs *ₚ prodL ys)
  prodL-++ [] ys = ≈-sym (*-identityˡ (prodL ys))
  prodL-++ (x ∷ xs) ys = ≈-trans (*-congʳ (poly-of x) (prodL-++ xs ys)) (≈-sym (*-assoc (poly-of x) (prodL xs) (prodL ys)))

  lt-sum : ∀ j δ → suc j ≤ j ℕ.+ suc δ
  lt-sum zero δ = s≤s z≤n
  lt-sum (suc j) δ = s≤s (lt-sum j δ)

  lt-suc : ∀ n → n < suc n
  lt-suc zero = s≤s z≤n
  lt-suc (suc n) = s≤s (lt-suc n)

  -- Degree zero: f = 1.
  factor-zero : ∀ {f} → MonicOf f zero → f ≈ₚ prodL []
  factor-zero {f} M = coeffs λ { zero → MonicOf.top M ; (suc n) → MonicOf.above M (suc n) (s≤s z≤n) }

  -- One step: a monic polynomial of degree suc k is irreducible or has a proper factor.
  factor-step : ∀ {f k} → (∀ {g d} → MonicOf g d → d ℕ.< suc k → Σ (List MonicIrr) (λ fs → g ≈ₚ prodL fs))
    → MonicOf f (suc k) → Σ (List MonicIrr) (λ fs → f ≈ₚ prodL fs)
  factor-step {f} {k} IH M with irr-or-witness k f M
  ... | inj₁ I = factor-of I M ∷ [] , ≈-sym (*-identityʳ f)
  ... | inj₂ (δ , le , (i , divides h eq)) = proj₁ fq-res ++ proj₁ fg-res , ≈-trans eq
      (≈-trans (*-cong (proj₂ fq-res) (proj₂ fg-res)) (≈-sym (prodL-++ (proj₁ fq-res) (proj₁ fg-res))))
    where
    g = monicAt (suc δ) i
    Mg : MonicOf g (suc δ)
    Mg = monic-of (Vec.map from (VC.decode q (suc δ) i))
    Gg : Degree g (suc δ)
    Gg = monic-degree Mg
    qdeg : Σ ℕ (λ j → Degree h j × (j ℕ.+ suc δ ≡ suc k))
    qdeg = quot-degree {f} {h} {g} {suc k} {suc δ} eq (monic-degree M) Gg
    j = proj₁ qdeg
    Jq = proj₁ (proj₂ qdeg)
    jδ = proj₂ (proj₂ qdeg)
    -- The leading coefficient of h is 1.
    q-top : coeff h j ≡ 1#
    q-top = trans (sym (*-1ʳ (coeff h j)))
      (trans (cong (coeff h j *_) (sym (MonicOf.top Mg)))
        (trans (sym (top-* Jq Gg))
          (trans (sym (at eq (j ℕ.+ suc δ))) (trans (cong (coeff f) jδ) (MonicOf.top M)))))
    Mq : MonicOf h j
    Mq = monic-of-degree q-top (Degree.above Jq)
    fq-res = IH Mq (subst (λ x → suc j ≤ x) jδ (lt-sum j δ))
    fg-res = IH Mg (s≤s le)

  degree-case : ∀ {f m} → (∀ {g d} → MonicOf g d → d ℕ.< m → Σ (List MonicIrr) (λ fs → g ≈ₚ prodL fs))
    → MonicOf f m → Σ (List MonicIrr) (λ fs → f ≈ₚ prodL fs)
  degree-case {m = zero} _ M = [] , factor-zero M
  degree-case {m = suc k} IH M = factor-step IH M

  pred-≤ : ∀ {m n} → suc m ≤ suc n → m ≤ n
  pred-≤ (s≤s p) = p

  -- Strong induction on the degree bound n.
  factor-below : ∀ n {f m} → MonicOf f m → m ℕ.< n → Σ (List MonicIrr) (λ fs → f ≈ₚ prodL fs)
  factor-below zero _ ()
  factor-below (suc n) {f} {m} M lt with ℕP.<-cmp m n
  ... | tri< lt' _ _ = factor-below n M lt'
  ... | tri≈ _ refl _ = degree-case (λ Mg dlt → factor-below n Mg dlt) M
  ... | tri> _ _ gt = ⊥-elim (ℕP.<⇒≱ gt (pred-≤ lt))

  -- Every monic polynomial is a product of monic irreducible polynomials.
  factor : ∀ {f m} → MonicOf f m → Σ (List MonicIrr) (λ fs → f ≈ₚ prodL fs)
  factor {f} {m} M = factor-below (suc m) M (lt-suc m)

  ----------------------------------------------------------------------
  -- Uniqueness of the factorisation: two factorisations of the same
  -- polynomial are permutations of each other, up to equality of polynomials.

  ≡⇒≈ : ∀ {p r} → p ≡ r → p ≈ₚ r
  ≡⇒≈ refl = ≈-refl

  MI-setoid : Setoid lzero lzero
  MI-setoid = record
    { Carrier = MonicIrr
    ; _≈_ = λ x y → poly-of x ≈ₚ poly-of y
    ; isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans }
    }

  module Perm = PS MI-setoid
  module Eq = EqS MI-setoid
  open Perm using (_↭_)

  ↭-id : ∀ xs → xs ↭ xs
  ↭-id xs = Perm.refl Eq.≋-refl

  const1-degree : Degree (const 1#) 0
  const1-degree = degree-at (λ z → nontrivial z) (λ { (suc n) _ → refl })

  suc+≢0 : ∀ j k → j ℕ.+ suc k ≡ 0 → ⊥
  suc+≢0 j k eq with trans (sym (ℕP.+-suc j k)) eq
  ... | ()

  -- The constant polynomial 1 has no irreducible divisor.
  not-divides-one : ∀ {P k} → MF.Irreducible P k → ¬ (P ∣ const 1#)
  not-divides-one {P} {k} I (divides h eq) with quot-degree {const 1#} {h} {P} {0} {suc k} eq const1-degree (MF.Irreducible.f-degree I)
  ... | j , _ , jk = suc+≢0 j k jk

  -- Two monic irreducible polynomials, one dividing the other, are equal.
  assoc : ∀ {P Q k l} → MF.Irreducible P k → MonicOf P (suc k) → MF.Irreducible Q l → MonicOf Q (suc l) →
    P ∣ Q → Q ≈ₚ P
  assoc {P} {Q} {k} {l} IP MP IQ MQ (divides h eq) with MF.Irreducible.divisors IQ (divides h eq) (monic-degree MP)
  ... | inj₁ ()
  ... | inj₂ eqsl with quot-degree {Q} {h} {P} {suc l} {suc k} eq (monic-degree MQ) (monic-degree MP)
  ...   | j , Dh , jk = ≈-trans eq (≈-trans (*-congˡ P hc1) (*-identityˡ P))
    where
    j0 : j ≡ 0
    j0 = ℕP.+-cancelʳ-≡ (suc k) j 0 (trans jk (sym eqsl))
    DH0 : Degree h 0
    DH0 = subst (λ x → Degree h x) j0 Dh
    c≡1 : coeff h 0 ≡ 1#
    c≡1 = trans (sym (*-1ʳ (coeff h 0)))
      (trans (cong (coeff h 0 *_) (sym (MonicOf.top MP)))
        (trans (sym (top-* DH0 (monic-degree MP)))
          (trans (sym (at eq (suc k))) (trans (cong (coeff Q) eqsl) (MonicOf.top MQ)))))
    hc1 : h ≈ₚ const 1#
    hc1 = ≈-trans (MF.constant DH0) (≡⇒≈ (cong const c≡1))

  -- Every irreducible divisor of a product of factors divides one of them.
  remove : ∀ {P k} → MF.Irreducible P k → (gs : List MonicIrr) → P ∣ prodL gs →
    Σ (List MonicIrr) (λ gs1 → Σ MonicIrr (λ Q → Σ (List MonicIrr) (λ gs2 →
      (gs ≡ gs1 ++ Q ∷ gs2) × (P ∣ poly-of Q))))
  remove I [] d = ⊥-elim (not-divides-one I d)
  remove {P} I (R ∷ gs') (divides h eq) with MF.euclid-lemma (poly-of R) (prodL gs') I (divides h eq)
  ... | inj₁ dR = [] , R , gs' , refl , dR
  ... | inj₂ dG with remove I gs' dG
  ...   | gs1 , Q , gs2 , e , dQ = R ∷ gs1 , Q , gs2 , cong (R ∷_) e , dQ

  -- Moving an element that is equal to the one removed.
  ins : ∀ gs1 {x y} gs2 → poly-of x ≈ₚ poly-of y → (x ∷ (gs1 ++ gs2)) ↭ (gs1 ++ y ∷ gs2)
  ins [] {x} {y} gs2 e = Perm.prep e (↭-id gs2)
  ins (z ∷ gs1) {x} {y} gs2 e = Perm.trans (Perm.swap {x = x} {y = z} {x′ = x} {y′ = z} ≈-refl ≈-refl (↭-id _))
    (Perm.prep ≈-refl (ins gs1 gs2 e))

  assoc-MI : ∀ {P k} → MF.Irreducible P k → MonicOf P (suc k) → (Q : MonicIrr) → P ∣ poly-of Q → poly-of Q ≈ₚ P
  assoc-MI I M (factor-of IQ MQ) d = assoc I M IQ MQ d

  -- Uniqueness: equal products give permutations.
  perm : ∀ fs gs → prodL fs ≈ₚ prodL gs → fs ↭ gs
  perm [] [] _ = ↭-id []
  perm [] (factor-of {P} I M ∷ gs') e = ⊥-elim (not-divides-one I (divides (prodL gs') (≈-trans e (*-comm P (prodL gs')))))
  perm (factor-of {P} {k} I M ∷ fs') gs e with remove I gs (divides (prodL fs') (≈-trans (≈-sym e) (*-comm P (prodL fs'))))
  ... | gs1 , Q , gs2 , gseq , dQ = subst (λ ys → (factor-of I M ∷ fs') ↭ ys) (sym gseq)
      (Perm.trans (Perm.prep {x = factor-of I M} {y = factor-of I M} ≈-refl IH)
        (ins gs1 {factor-of I M} {Q} gs2 (≈-sym qe)))
    where
    qe : poly-of Q ≈ₚ P
    qe = assoc-MI I M Q dQ
    Ag = prodL gs1
    Bg = prodL gs2
    gsEq : prodL gs ≈ₚ Ag *ₚ (poly-of Q *ₚ Bg)
    gsEq = ≈-trans (≡⇒≈ (cong prodL gseq)) (prodL-++ gs1 (Q ∷ gs2))
    t1 : Ag *ₚ (P *ₚ Bg) ≈ₚ P *ₚ (Ag *ₚ Bg)
    t1 = ≈-trans (≈-sym (*-assoc Ag P Bg)) (≈-trans (*-congˡ Bg (*-comm Ag P)) (*-assoc P Ag Bg))
    eqPF : P *ₚ prodL fs' ≈ₚ P *ₚ (Ag *ₚ Bg)
    eqPF = ≈-trans e (≈-trans gsEq (≈-trans (*-congʳ Ag (*-congˡ Bg qe)) t1))
    FA : prodL fs' ≈ₚ Ag *ₚ Bg
    FA = Deg.Domain.cancel MF.integral P (degree-nonzero (monic-degree M)) eqPF
    IH : fs' ↭ (gs1 ++ gs2)
    IH = perm fs' (gs1 ++ gs2) (≈-trans FA (≈-sym (prodL-++ gs1 gs2)))
