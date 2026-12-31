{-# OPTIONS --safe --without-K #-}
-- Resultant and discriminant of a split monic polynomial, as products over
-- its roots.
--
-- For f = Π (X − a), a in a list `as`, over a discrete field, let
-- Res(f, g) = Π g(a) (`res`). Then
--   * `res-mulʳ`, `res-mulˡ`: Res is multiplicative in both arguments
--     (Res(f₁f₂, g) = Res(f₁, g)·Res(f₂, g) with `factors-++`);
--   * `res≢0⇒coprime`, `coprime⇒res≢0`: Res(f, g) ≠ 0 iff f and g are coprime;
--   * `coprime-derivative⇒distinct`, `distinct⇒coprime-derivative`: f and f′ are
--     coprime iff the roots are
--     distinct. Res(f, f′) is the discriminant of f up to the sign
--     (−1)^{n(n−1)/2}.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §8, Proposition 8.3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.DiscriminantRoots {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Congruence isField
open import Algebra.Polynomial.Derivative isField
open import Algebra.Polynomial.Roots isField _≟_ using (lin; eval-lin; root-factor)
open import Algebra.Polynomial.MonogenicField isField _≟_ inverse using (integral)
open import Algebra.Polynomial.ResultantCriterion isField _≟_ inverse 1≢0 using (common-root)
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver Ring as S
import Polynomial.IntegerSolver polyRing as P
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
private module F = CommutativeRing Ring

factors : List A → Poly
factors [] = const 1#
factors (a ∷ as) = lin a *ₚ factors as

res : List A → Poly → A
res [] g = 1#
res (a ∷ as) g = eval g a * res as g

factors-++ : ∀ as bs → factors (as ++ bs) ≈ₚ factors as *ₚ factors bs
factors-++ [] bs = ≈-sym (*-identityˡ (factors bs))
factors-++ (a ∷ as) bs = ≈-trans (*-congʳ (lin a) (factors-++ as bs)) (≈-sym (*-assoc (lin a) (factors as) (factors bs)))

res-mulˡ : ∀ as bs g → res (as ++ bs) g ≡ res as g * res bs g
res-mulˡ [] bs g = sym (F.*-identityˡ _)
res-mulˡ (a ∷ as) bs g = trans (cong (eval g a *_) (res-mulˡ as bs g)) (sym (F.*-assoc _ _ _))

res-mulʳ : ∀ as g h → res as (g *ₚ h) ≡ res as g * res as h
res-mulʳ [] g h = sym (F.*-identityˡ 1#)
res-mulʳ (a ∷ as) g h = trans (cong₂ _*_ (eval-* g h a) (res-mulʳ as g h))
  (S.solve 4 (λ x y u v → (x S.:* y) S.:* (u S.:* v) S.:= (x S.:* u) S.:* (y S.:* v)) refl (eval g a) (eval h a) (res as g) (res as h))

private
  cop-sym : ∀ p q → Coprime p q → Coprime q p
  cop-sym p q (bezout-data s t e) = bezout-data t s (≈-trans e (+-comm (s *ₚ p) (t *ₚ q)))

  Nonroots : Poly → List A → Set
  Nonroots g = All (λ a → eval g a ≢ 0#)

  res≢0⇒ : ∀ as g → res as g ≢ 0# → Nonroots g as
  res≢0⇒ [] g _ = []
  res≢0⇒ (a ∷ as) g nz =
    (λ z → nz (trans (cong (_* res as g) z) (F.zeroˡ _))) ∷
    res≢0⇒ as g (λ z → nz (trans (cong (eval g a *_) z) (F.zeroʳ _)))

  ⇒res≢0 : ∀ as g → Nonroots g as → res as g ≢ 0#
  ⇒res≢0 [] g _ = 1≢0
  ⇒res≢0 (a ∷ as) g (x ∷ xs) = integral x (⇒res≢0 as g xs)

  lin-root : ∀ a → eval (lin a) a ≡ 0#
  lin-root a = trans (eval-lin a a) (F.-‿inverseʳ a)

  factors-root : ∀ a as → eval (factors (a ∷ as)) a ≡ 0#
  factors-root a as = trans (eval-* (lin a) (factors as) a)
    (trans (cong (_* eval (factors as) a) (lin-root a)) (F.zeroˡ _))

  factors-tail-root : ∀ a as b → eval (factors as) b ≡ 0# → eval (factors (a ∷ as)) b ≡ 0#
  factors-tail-root a as b z = trans (eval-* (lin a) (factors as) b)
    (trans (cong (eval (lin a) b *_) z) (F.zeroʳ _))

  -- A nonroot of g has X − a coprime to g.
  lin-coprime : ∀ a g → eval g a ≢ 0# → Coprime (lin a) g
  lin-coprime a g nz with inverse (eval g a) nz | root-factor a (g +ₚ (-ₚ const (eval g a))) at-a
    where
    at-a : eval (g +ₚ (-ₚ const (eval g a))) a ≡ 0#
    at-a = trans (eval-+ g (-ₚ const (eval g a)) a)
      (trans (cong (eval g a +_) (trans (eval-neg (const (eval g a)) a)
        (cong -_ (trans (cong (eval g a +_) (F.zeroʳ a)) (F.+-identityʳ _)))))
      (F.-‿inverseʳ _))
  ... | v , vc | divides q e = bezout-data (-ₚ (const v *ₚ q)) (const v) (≈-sym (begin
    (-ₚ (const v *ₚ q)) *ₚ lin a +ₚ const v *ₚ g
      ≈⟨ P.solve 4 (λ v q l g → (P.:- (v P.:* q)) P.:* l P.:+ v P.:* g P.:= v P.:* (g P.:- q P.:* l)) ≈-refl (const v) q (lin a) g ⟩
    const v *ₚ (g +ₚ (-ₚ (q *ₚ lin a)))
      ≈⟨ *-congʳ (const v) rest ⟩
    const v *ₚ const (eval g a)
      ≈⟨ unit ⟩
    const 1# ∎))
    where
    c = eval g a
    rest : g +ₚ (-ₚ (q *ₚ lin a)) ≈ₚ const c
    rest = begin
      g +ₚ (-ₚ (q *ₚ lin a))                        ≈⟨ +-cong ≈-refl (neg-cong (≈-sym e)) ⟩
      g +ₚ (-ₚ (g +ₚ (-ₚ const c)))                 ≈⟨ P.solve 2 (λ g c → g P.:- (g P.:- c) P.:= c) ≈-refl g (const c) ⟩
      const c                                       ∎
    unit : const v *ₚ const c ≈ₚ const 1#
    unit = coeffs λ
      { zero → trans (F.+-identityʳ (v * c)) (trans (F.*-comm v c) vc)
      ; (suc zero) → refl
      ; (suc (suc n)) → refl }
      where open import Data.Nat.Base using (zero; suc)

  nonroots⇒coprime : ∀ as g → Nonroots g as → Coprime (factors as) g
  nonroots⇒coprime [] g _ = cop-one
    where
    cop-one : Coprime (const 1#) g
    cop-one = bezout-data (const 1#) [] (≈-sym (≈-trans (+-identityʳₚ _) (*-identityˡ _)))
  nonroots⇒coprime (a ∷ as) g (x ∷ xs) =
    cop-sym g (factors (a ∷ as)) (coprime-* (cop-sym (lin a) g (lin-coprime a g x))
      (cop-sym (factors as) g (nonroots⇒coprime as g xs)))

  coprime⇒nonroots : ∀ as g → Coprime (factors as) g → Nonroots g as
  coprime⇒nonroots [] g _ = []
  coprime⇒nonroots (a ∷ as) g C@(bezout-data s t e) =
    (λ z → common-root {factors (a ∷ as)} {g} a (factors-root a as) z C) ∷
    coprime⇒nonroots as g (bezout-data (s *ₚ lin a) t
      (≈-trans e (+-cong (≈-sym (*-assoc s (lin a) (factors as))) ≈-refl)))

res≢0⇒coprime : ∀ as g → res as g ≢ 0# → Coprime (factors as) g
res≢0⇒coprime as g nz = nonroots⇒coprime as g (res≢0⇒ as g nz)

coprime⇒res≢0 : ∀ as g → Coprime (factors as) g → res as g ≢ 0#
coprime⇒res≢0 as g C = ⇒res≢0 as g (coprime⇒nonroots as g C)

private
  lin-derivative : ∀ a → (lin a) ′ ≈ₚ const 1#
  lin-derivative a = coeffs λ
    { zero → F.+-identityʳ 1#
    ; (suc zero) → refl
    ; (suc (suc n)) → refl }
    where open import Data.Nat.Base using (zero; suc)

  -- (a ∷ as)′ = factors as + (X − a)·(factors as)′, evaluated.
  eval-derivative : ∀ a as b → eval (factors (a ∷ as) ′) b ≡
    eval (factors as) b + eval (lin a) b * eval (factors as ′) b
  eval-derivative a as b = trans (eval-cong b (≈-trans (deriv-* (lin a) (factors as))
      (+-cong (≈-trans (*-congˡ (factors as) (lin-derivative a)) (*-identityˡ (factors as))) ≈-refl)))
    (trans (eval-+ (factors as) (lin a *ₚ factors as ′) b) (cong (eval (factors as) b +_) (eval-* (lin a) (factors as ′) b)))

  at-head : ∀ a as → eval (factors (a ∷ as) ′) a ≡ eval (factors as) a
  at-head a as = trans (eval-derivative a as a)
    (trans (cong (λ v → eval (factors as) a + v * eval (factors as ′) a) (lin-root a))
    (trans (cong (eval (factors as) a +_) (F.zeroˡ _)) (F.+-identityʳ _)))

  at-root : ∀ a as b → eval (factors as) b ≡ 0# →
    eval (factors (a ∷ as) ′) b ≡ eval (lin a) b * eval (factors as ′) b
  at-root a as b z = trans (eval-derivative a as b)
    (trans (cong (_+ (eval (lin a) b * eval (factors as ′) b)) z) (F.+-identityˡ _))

  -- Every member of as is a root.
  roots : ∀ as → All (λ b → eval (factors as) b ≡ 0#) as
  roots [] = []
  roots (a ∷ as) = factors-root a as ∷ map-all (factors-tail-root a as _) (roots as)
    where open import Data.List.Relation.Unary.All using () renaming (map to map-all)

  head-nonroot⇔ : ∀ a as → eval (factors as) a ≢ 0# → All (a ≢_) as
  head-nonroot⇔ a as nz = go as (roots as)
    where
    go : ∀ bs → All (λ b → eval (factors as) b ≡ 0#) bs → All (a ≢_) bs
    go [] [] = []
    go (b ∷ bs) (z ∷ zs) = (λ { refl → nz z }) ∷ go bs zs

  distinct-nonroot : ∀ a as → All (a ≢_) as → eval (factors as) a ≢ 0#
  distinct-nonroot a [] [] z = 1≢0 (trans (sym (trans (cong (1# +_) (F.zeroʳ a)) (F.+-identityʳ 1#))) z)
  distinct-nonroot a (b ∷ bs) (ne ∷ rest) z =
    integral lin≢0 (distinct-nonroot a bs rest) (trans (sym (eval-* (lin b) (factors bs) a)) z)
    where
    lin≢0 : eval (lin b) a ≢ 0#
    lin≢0 q = ne (trans (S.solve 2 (λ a b → a S.:= (a S.:+ (S.:- b)) S.:+ b) refl a b)
      (trans (cong (_+ b) (trans (sym (eval-lin b a)) q)) (F.+-identityˡ b)))

  -- Nonvanishing of f′ on the roots, by induction on the list.
  derivative⇒distinct : ∀ as → Nonroots (factors as ′) as → AllPairs _≢_ as
  derivative⇒distinct [] _ = []
  derivative⇒distinct (a ∷ as) (x ∷ xs) =
    head-nonroot⇔ a as (λ z → x (trans (at-head a as) z)) ∷ derivative⇒distinct as (go as (roots as) xs)
    where
    go : ∀ bs → All (λ b → eval (factors as) b ≡ 0#) bs →
      All (λ b → eval (factors (a ∷ as) ′) b ≢ 0#) bs → Nonroots (factors as ′) bs
    go [] [] [] = []
    go (b ∷ bs) (z ∷ zs) (n ∷ ns) =
      (λ q → n (trans (at-root a as b z) (trans (cong (eval (lin a) b *_) q) (F.zeroʳ _)))) ∷ go bs zs ns

  distinct⇒derivative : ∀ as → AllPairs _≢_ as → Nonroots (factors as ′) as
  distinct⇒derivative [] [] = []
  distinct⇒derivative (a ∷ as) (fresh ∷ rest) =
    (λ z → distinct-nonroot a as fresh (trans (sym (at-head a as)) z)) ∷
    go as fresh (roots as) (distinct⇒derivative as rest)
    where
    go : ∀ bs → All (a ≢_) bs → All (λ b → eval (factors as) b ≡ 0#) bs → Nonroots (factors as ′) bs →
      All (λ b → eval (factors (a ∷ as) ′) b ≢ 0#) bs
    go [] [] [] [] = []
    go (b ∷ bs) (ne ∷ nes) (z ∷ zs) (n ∷ ns) =
      (λ q → integral lin≢0 n (trans (sym (at-root a as b z)) q)) ∷ go bs nes zs ns
      where
      lin≢0 : eval (lin a) b ≢ 0#
      lin≢0 q = ne (sym (trans (S.solve 2 (λ a b → a S.:= (a S.:+ (S.:- b)) S.:+ b) refl b a)
        (trans (cong (_+ a) (trans (sym (eval-lin a b)) q)) (F.+-identityˡ a))))

coprime-derivative⇒distinct : ∀ as → Coprime (factors as) (factors as ′) → AllPairs _≢_ as
coprime-derivative⇒distinct as C = derivative⇒distinct as (coprime⇒nonroots as (factors as ′) C)

distinct⇒coprime-derivative : ∀ as → AllPairs _≢_ as → Coprime (factors as) (factors as ′)
distinct⇒coprime-derivative as D = nonroots⇒coprime as (factors as ′) (distinct⇒derivative as D)
