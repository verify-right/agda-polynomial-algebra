{-# OPTIONS --safe --without-K #-}
-- Clearing the f-power denominators of Hasse derivatives of f^E · X^j.
--
-- Let f be a polynomial of degree at most d over a commutative ring, k ≤ E and
-- H_k the k-th Hasse derivative (`Algebra.Polynomial.HasseDeriv`). Then
--   f^k · H_k(f^E · X^j) = f^E · B   with   deg B ≤ k·d + j          (`clearing`).
-- Proof. By the Leibniz rule H_k(f^E X^j) = Σ_{i ≤ k} H_i(f^E) · H_{k-i}(X^j),
-- and by induction on E (again with Leibniz) H_i(f^E) = f^{E-i} · A with
-- deg A ≤ i·d (`hasse-pow`), for i ≤ E. Multiplying by f^k = f^i · f^{k-i}
-- turns each term into f^E · (f^{k-i} · A · H_{k-i}(X^j)). Only the fact that
-- H_k does not raise the degree bound (`hasse-below`) enters the degree count.
-- "deg ≤ n" is `Below _ (suc n)` of `Algebra.Polynomial.DegreeBound`.
-- This is the step "f^k · D^k(f^E X^j) is divisible by f^E" in Stepanov's
-- method. Source: Mathlib/PaperLib `exists_hasseDeriv_pow_eq` and
-- `exists_mul_hasseDeriv_pow_mul_X_pow_eq` (Stepanov.lean); W. M. Schmidt,
-- Equations over Finite Fields, Chapter I, Lemma 3A.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.Definitions
module Algebra.Polynomial.HasseClearing {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing hiding (_+_; _*_)
open import Algebra.Polynomial.DegreeBound isRing using (Below; below; vanish; below-*; below-+)
open import Algebra.Polynomial.HasseDeriv isRing
open import Polynomial.ListTaylor Ring using (pow)
import Polynomial.BoundedSum as BS
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong; subst) renaming (trans to ≡-trans)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

private
  module PR = CommutativeRing polyRing

  Sum : ℕ → (ℕ → Poly) → Poly
  Sum = BS.sumN polyRing

  ≈ℕ : ∀ a b r → b + (a + r) ≡ (a + b) + r
  ≈ℕ a b r = ≡-trans (sym (ℕP.+-assoc b a r)) (cong (_+ r) (ℕP.+-comm b a))

  *ₗ : ∀ x {y z} → y ≈ₚ z → x *ₚ y ≈ₚ x *ₚ z
  *ₗ x e = *-cong {x} {x} ≈-refl e

  reflexive : ∀ {p q} → p ≡ q → p ≈ₚ q
  reflexive refl = ≈-refl

  -- x (y z) = y (x z)
  cmove : ∀ x y z → x *ₚ (y *ₚ z) ≈ₚ y *ₚ (x *ₚ z)
  cmove x y z = begin
    x *ₚ (y *ₚ z) ≈⟨ ≈-sym (*-assoc x y z) ⟩
    (x *ₚ y) *ₚ z ≈⟨ *-cong (*-comm x y) ≈-refl ⟩
    (y *ₚ x) *ₚ z ≈⟨ *-assoc y x z ⟩
    y *ₚ (x *ₚ z) ∎

------------------------------------------------------------------------
-- Powers.

module _ (f : Poly) where

  pow-+ : ∀ x y → pow f (x + y) ≈ₚ pow f x *ₚ pow f y
  pow-+ zero y = ≈-sym (*-identityˡ (pow f y))
  pow-+ (suc x) y = ≈-trans (*-cong {f} {f} ≈-refl (pow-+ x y)) (≈-sym (*-assoc f (pow f x) (pow f y)))

  pow-below : ∀ {d} → Below f (suc d) → ∀ e → Below (pow f e) (suc (e * d))
  pow-below F zero = below λ { (suc i) _ → refl }
  pow-below {d} F (suc e) = subst (Below (f *ₚ pow f e)) (ℕP.+-suc d (e * d)) (below-* F (pow-below F e))

X-below : ∀ j → Below (pow X j) (suc j)
X-below zero = below λ { (suc i) _ → refl }
X-below (suc j) = below-* {m = 1} X<2 (X-below j)
  where
  X<2 : Below X 2
  X<2 = below λ { zero () ; (suc zero) (s≤s ()) ; (suc (suc i)) _ → refl }

------------------------------------------------------------------------
-- Clearing: p = f^e · B for some B below N.

module _ (f : Poly) where

  Clear : ℕ → ℕ → Poly → Set _
  Clear e N p = Σ Poly λ B → Below B N × (p ≈ₚ pow f e *ₚ B)

  clear-cong : ∀ {e N p q} → q ≈ₚ p → Clear e N p → Clear e N q
  clear-cong eq (B , BB , pe) = B , BB , ≈-trans eq pe

  clear-zero : ∀ e N → Clear e N []
  clear-zero e N = [] , below (λ _ _ → refl) , ≈-sym (≈-trans (*-comm (pow f e) []) (zero-* {[]} (pow f e) ≈-refl))

  clear-+ : ∀ {e N p q} → Clear e N p → Clear e N q → Clear e N (p +ₚ q)
  clear-+ {e} (B , BB , pe) (C , BC , qe) = B +ₚ C , below-+ BB BC ,
    ≈-trans (+-cong pe qe) (≈-sym (*-distribˡ (pow f e) B C))

  clear-sum : ∀ {e N} m (g : ℕ → Poly) → (∀ a → a < m → Clear e N (g a)) → Clear e N (Sum m g)
  clear-sum {e} {N} zero g h = clear-zero e N
  clear-sum {e} {N} (suc m) g h = clear-+ {e} {N} {Sum m g} {g m} (clear-sum {e} {N} m g (λ a lt → h a (ℕP.m<n⇒m<1+n lt))) (h m ℕP.≤-refl)

------------------------------------------------------------------------
-- H_i (f^n) = f^(n-i) · A with deg A ≤ i·d.

module Powers (f : Poly) {d : ℕ} (F : Below f (suc d)) where

  Main : ℕ → ℕ → Set _
  Main i r = Σ Poly λ A → Below A (suc (i * d)) × (hasse i (pow f (i + r)) ≈ₚ pow f r *ₚ A)

  private
    main0 : ∀ i → Main i 0
    main0 i = hasse i (pow f (i + 0)) ,
      subst (λ n → Below (hasse i (pow f n)) (suc (i * d))) (sym (ℕP.+-identityʳ i)) (hasse-below i (pow-below f F i)) ,
      ≈-sym (*-identityˡ _)

    -- one Leibniz term, with the second index b and a + b = i
    term : ∀ r′ a b fuel → (∀ b′ r″ → b′ + r″ ≤ fuel → Main b′ r″) → b + (a + r′) ≤ fuel →
      Clear f (suc r′) (suc ((a + b) * d)) (hasse a f *ₚ hasse b (pow f ((a + b) + r′)))
    term r′ zero b fuel ih le with ih b (zero + r′) le
    ... | A₁ , BA , eqA = A₁ , BA ,
      (begin
        hasse 0 f *ₚ hasse b (pow f (b + r′)) ≈⟨ *-cong (hasse-zero f) eqA ⟩
        f *ₚ (pow f r′ *ₚ A₁)                  ≈⟨ ≈-sym (*-assoc f (pow f r′) A₁) ⟩
        pow f (suc r′) *ₚ A₁                   ∎)
    term r′ (suc a′) b fuel ih le with ih b (suc a′ + r′) le
    ... | A₁ , BA , eqA = pow f a′ *ₚ (A₁ *ₚ hasse (suc a′) f) ,
      subst (Below _) (arith a′ b d) (below-* (pow-below f F a′) (below-* BA (hasse-below (suc a′) F))) ,
      (begin
        hasse (suc a′) f *ₚ hasse b (pow f ((suc a′ + b) + r′))
          ≈⟨ *ₗ (hasse (suc a′) f) (≈-trans (reflexive (cong (λ n → hasse b (pow f n)) (sym eq1))) eqA) ⟩
        hasse (suc a′) f *ₚ (pow f (suc a′ + r′) *ₚ A₁)
          ≈⟨ *ₗ (hasse (suc a′) f) (*-cong {pow f (suc a′ + r′)} {pow f a′ *ₚ pow f (suc r′)} (≈-trans (reflexive (cong (pow f) (sym (ℕP.+-suc a′ r′)))) (pow-+ f a′ (suc r′))) (≈-refl {A₁})) ⟩
        hasse (suc a′) f *ₚ ((pow f a′ *ₚ pow f (suc r′)) *ₚ A₁)
          ≈⟨ shuffle (hasse (suc a′) f) (pow f a′) (pow f (suc r′)) A₁ ⟩
        pow f (suc r′) *ₚ (pow f a′ *ₚ (A₁ *ₚ hasse (suc a′) f)) ∎)
      where
      eq1 : b + (suc a′ + r′) ≡ (suc a′ + b) + r′
      eq1 = ≈ℕ (suc a′) b r′
      shuffle : ∀ H Pa Ps B → H *ₚ ((Pa *ₚ Ps) *ₚ B) ≈ₚ Ps *ₚ (Pa *ₚ (B *ₚ H))
      shuffle H Pa Ps B = begin
        H *ₚ ((Pa *ₚ Ps) *ₚ B) ≈⟨ *ₗ H (*-assoc Pa Ps B) ⟩
        H *ₚ (Pa *ₚ (Ps *ₚ B)) ≈⟨ cmove H Pa (Ps *ₚ B) ⟩
        Pa *ₚ (H *ₚ (Ps *ₚ B)) ≈⟨ *ₗ Pa (cmove H Ps B) ⟩
        Pa *ₚ (Ps *ₚ (H *ₚ B)) ≈⟨ cmove Pa Ps (H *ₚ B) ⟩
        Ps *ₚ (Pa *ₚ (H *ₚ B)) ≈⟨ *ₗ Ps (*ₗ Pa (*-comm H B)) ⟩
        Ps *ₚ (Pa *ₚ (B *ₚ H)) ∎
      arith : ∀ a′ b d → a′ * d + (b * d + suc d) ≡ suc ((suc a′ + b) * d)
      arith = solve 3 (λ a b d → a :* d :+ (b :* d :+ (con 1 :+ d)) := con 1 :+ ((con 1 :+ a :+ b) :* d)) refl

  absurd : ∀ x → suc x ≤ 0 → ⊥
  absurd _ ()

  main : ∀ fuel i r → i + r ≤ fuel → Main i r
  main fuel i zero le = main0 i
  main zero i (suc r′) le = Data.Empty.⊥-elim (absurd _ (subst (_≤ 0) (ℕP.+-suc i r′) le))
  main (suc fuel) i (suc r′) le = Aᵢ , BAᵢ , eq
    where
    le′ : i + r′ ≤ fuel
    le′ = ℕP.≤-pred (subst (_≤ suc fuel) (ℕP.+-suc i r′) le)

    -- the Leibniz term at a ≤ i
    termI : ∀ a → a < suc i → Clear f (suc r′) (suc (i * d)) (hasse a f *ₚ hasse (i ∸ a) (pow f (i + r′)))
    termI a lt = subst (λ i′ → Clear f (suc r′) (suc (i′ * d)) (hasse a f *ₚ hasse (i ∸ a) (pow f (i′ + r′)))) eq₁
      (term r′ a (i ∸ a) fuel (main fuel) le₂)
      where
      a≤i : a ≤ i
      a≤i = ℕP.≤-pred lt
      eq₁ : a + (i ∸ a) ≡ i
      eq₁ = ℕP.m+[n∸m]≡n a≤i
      eq₂ : (i ∸ a) + (a + r′) ≡ i + r′
      eq₂ = ≡-trans (sym (ℕP.+-assoc (i ∸ a) a r′)) (cong (_+ r′) (≡-trans (ℕP.+-comm (i ∸ a) a) eq₁))
      le₂ : (i ∸ a) + (a + r′) ≤ fuel
      le₂ = subst (_≤ fuel) (sym eq₂) le′

    S : Clear f (suc r′) (suc (i * d)) (Sum (suc i) (λ a → hasse a f *ₚ hasse (i ∸ a) (pow f (i + r′))))
    S = clear-sum f {suc r′} {suc (i * d)} (suc i) (λ a → hasse a f *ₚ hasse (i ∸ a) (pow f (i + r′))) termI

    Aᵢ : Poly
    Aᵢ = Σ.proj₁ S
    BAᵢ : Below Aᵢ (suc (i * d))
    BAᵢ = Data.Product.Base.proj₁ (Σ.proj₂ S)
    eq : hasse i (pow f (i + suc r′)) ≈ₚ pow f (suc r′) *ₚ Aᵢ
    eq = ≈-trans (hasse-cong i (reflexive (cong (pow f) (ℕP.+-suc i r′))))
      (≈-trans (leibniz i f (pow f (i + r′))) (Data.Product.Base.proj₂ (Σ.proj₂ S)))

  -- Hasse derivatives of f^n clear down to f^(n-i): H_i (f^(i+r)) = f^r · A, deg A ≤ i·d.
  hasse-pow : ∀ i r → Main i r
  hasse-pow i r = main (i + r) i r ℕP.≤-refl

  private
    *ᵣ : ∀ {x y} z → x ≈ₚ y → x *ₚ z ≈ₚ y *ₚ z
    *ᵣ z e = *-cong {_} {_} {z} {z} e ≈-refl

    arith : ∀ c i j d → c * d + (i * d + suc j) ≡ suc ((i + c) * d + j)
    arith = solve 4 (λ c i j d → c :* d :+ (i :* d :+ (con 1 :+ j)) := con 1 :+ ((i :+ c) :* d :+ j)) refl

    -- one Leibniz term of f^k · H_k(f^E · X^j), with i + c = k and i + r = E
    finalTerm : ∀ j i c r k E → i + c ≡ k → i + r ≡ E →
      Clear f E (suc (k * d + j)) (pow f k *ₚ (hasse i (pow f E) *ₚ hasse c (pow X j)))
    finalTerm j i c r k E refl refl with hasse-pow i r
    ... | A₁ , BA , eqA = pow f c *ₚ (A₁ *ₚ H) ,
      subst (Below _) (arith c i j d) (below-* (pow-below f F c) (below-* BA (hasse-below c (X-below j)))) ,
      (begin
        pow f (i + c) *ₚ (hasse i (pow f (i + r)) *ₚ H)
          ≈⟨ *-cong {pow f (i + c)} {pow f i *ₚ pow f c} {hasse i (pow f (i + r)) *ₚ H} {(pow f r *ₚ A₁) *ₚ H}
               (pow-+ f i c) (*ᵣ H eqA) ⟩
        (Pi *ₚ Pc) *ₚ ((Pr *ₚ A₁) *ₚ H)
          ≈⟨ *ₗ (Pi *ₚ Pc) (*-assoc Pr A₁ H) ⟩
        (Pi *ₚ Pc) *ₚ (Pr *ₚ (A₁ *ₚ H))
          ≈⟨ *-assoc Pi Pc _ ⟩
        Pi *ₚ (Pc *ₚ (Pr *ₚ (A₁ *ₚ H)))
          ≈⟨ *ₗ Pi (cmove Pc Pr (A₁ *ₚ H)) ⟩
        Pi *ₚ (Pr *ₚ (Pc *ₚ (A₁ *ₚ H)))
          ≈⟨ ≈-sym (*-assoc Pi Pr _) ⟩
        (Pi *ₚ Pr) *ₚ (Pc *ₚ (A₁ *ₚ H))
          ≈⟨ *ᵣ (Pc *ₚ (A₁ *ₚ H)) (≈-sym (pow-+ f i r)) ⟩
        pow f (i + r) *ₚ (Pc *ₚ (A₁ *ₚ H)) ∎)
      where
      H = hasse c (pow X j)
      Pi = pow f i
      Pc = pow f c
      Pr = pow f r

  -- f^k · H_k(f^E · X^j) = f^E · B with deg B ≤ k·d + j, for k ≤ E.
  clearing : ∀ k E j → k ≤ E →
    Clear f E (suc (k * d + j)) (pow f k *ₚ hasse k (pow f E *ₚ pow X j))
  clearing k E j k≤E = clear-cong f {E} {suc (k * d + j)} eq
    (clear-sum f {E} {suc (k * d + j)} (suc k) (λ i → pow f k *ₚ (hasse i (pow f E) *ₚ hasse (k ∸ i) (pow X j))) termK)
    where
    eq : pow f k *ₚ hasse k (pow f E *ₚ pow X j) ≈ₚ
         Sum (suc k) (λ i → pow f k *ₚ (hasse i (pow f E) *ₚ hasse (k ∸ i) (pow X j)))
    eq = ≈-trans (*ₗ (pow f k) (leibniz k (pow f E) (pow X j)))
      (BS.sumN-scale polyRing (suc k) (pow f k) (λ i → hasse i (pow f E) *ₚ hasse (k ∸ i) (pow X j)))
    termK : ∀ i → i < suc k → Clear f E (suc (k * d + j)) (pow f k *ₚ (hasse i (pow f E) *ₚ hasse (k ∸ i) (pow X j)))
    termK i lt = finalTerm j i (k ∸ i) (E ∸ i) k E (ℕP.m+[n∸m]≡n i≤k) (ℕP.m+[n∸m]≡n (ℕP.≤-trans i≤k k≤E))
      where i≤k = ℕP.≤-pred lt

------------------------------------------------------------------------
-- The bound as a Degree statement, over a ring with decidable equality.

module WithDegree (_≟_ : Relation.Binary.Definitions.DecidableEquality A) where
  open import Algebra.Polynomial.Degree isRing _≟_ using (Degree; Zero; View; view; zero-poly; degree)
  open import Algebra.Polynomial.DegreeBound isRing using (module Decidable)
  open Decidable _≟_ using (below-degree)
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

  -- A polynomial with deg < suc n is zero or has some degree e ≤ n.
  zero-or-degree : ∀ {B n} → Below B (suc n) → Zero B ⊎ Σ ℕ λ e → Degree B e × e ≤ n
  zero-or-degree {B} BB with view B
  ... | zero-poly z = inj₁ z
  ... | degree e D _ = inj₂ (e , D , ℕP.≤-pred (below-degree D BB))

  -- f^k · H_k(f^E · X^j) = f^E · B, where B = 0 or deg B ≤ k·d + j.
  clearing-degree : ∀ f {d} (F : Below f (suc d)) k E j → k ≤ E →
    Σ Poly λ B → (Zero B ⊎ Σ ℕ λ e → Degree B e × e ≤ k * d + j)
      × (pow f k *ₚ hasse k (pow f E *ₚ pow X j) ≈ₚ pow f E *ₚ B)
  clearing-degree f F k E j k≤E = degrees (Powers.clearing f F k E j k≤E)
    where
    degrees : ∀ {n} {P : Poly → Set} → Σ Poly (λ B → Below B (suc n) × P B) →
      Σ Poly λ B → (Zero B ⊎ Σ ℕ λ e → Degree B e × e ≤ n) × P B
    degrees (B , BB , eq) = B , zero-or-degree BB , eq
