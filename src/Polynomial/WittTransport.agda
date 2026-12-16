{-# OPTIONS --safe --without-K #-}
-- Truncated Witt addition over an arbitrary commutative ring T with a ring homomorphism φ : ℤ → T.
-- SWT u v i = S_i(u₀..u_{K−1}, v₀..v_{K−1}) evaluates the universal polynomial S_i ∈ ℤ[x,y] (`Polynomial.WittAddition`).
-- `SW-nat`: a ring homomorphism h : ℤ[x,y,z] → T that is φ on ℤ commutes with Witt addition,
--     h (SW u v i) = SWT (h∘u) (h∘v) i,
-- which carries the ring laws proved in `Polynomial.WittAssoc` over ℤ[x,y,z] to every T (`Polynomial.WittLaws`).
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Integer.Base using (ℤ)
import Data.Integer.Properties as ℤP
module Polynomial.WittTransport (K n : ℕ) (prime : Prime (suc n))
  {c ℓ} (T : CommutativeRing c ℓ)
  (φ : ℤ → CommutativeRing.Carrier T)
  (φ-hom : IsRingHomomorphism (CommutativeRing.rawRing ℤP.+-*-commutativeRing) (CommutativeRing.rawRing T) φ) where

open import Data.Fin.Base using (Fin; splitAt; toℕ)
open import Data.Sum.Base using ([_,_]′; _⊎_; inj₁; inj₂)
import Relation.Binary.PropositionalEquality as ≡
open import Polynomial.Multivariate ℤP.+-*-commutativeRing using (Multi; embed; var; subst; subst-hom; subst-var; subst-embed; module Eval)
import Polynomial.WittAddition K n prime as W2
import Polynomial.Multivariate
private
  k2 = K ℕ.+ K
  k3 = (K ℕ.+ K) ℕ.+ K
  module T = CommutativeRing T
  module B = CommutativeRing (Multi k3)
module ET = Eval T φ φ-hom

-- Evaluation at a pair of sequences.
ρT : (ℕ → T.Carrier) → (ℕ → T.Carrier) → Fin k2 → T.Carrier
ρT u v j = [ (λ a → u (toℕ a)) , (λ a → v (toℕ a)) ]′ (splitAt K j)

SWT : (ℕ → T.Carrier) → (ℕ → T.Carrier) → ℕ → T.Carrier
SWT u v i = ET.ev k2 (W2.S i) (ρT u v)

PWT : (ℕ → T.Carrier) → (ℕ → T.Carrier) → ℕ → T.Carrier
PWT u v i = ET.ev k2 (W2.P i) (ρT u v)

import Polynomial.WittAssoc K n prime as WA
import Algebra.Morphism.Construct.Composition as Comp

module Nat (h : B.Carrier → T.Carrier)
  (h-hom : IsRingHomomorphism B.rawRing T.rawRing h)
  (h-φ : ∀ a → h (embed k3 a) T.≈ φ a) where
  module Hh = IsRingHomomorphism h-hom

  ρ-nat : ∀ u v j → ρT (λ i → h (u i)) (λ i → h (v i)) j T.≈ h (WA.ρ u v j)
  ρ-nat u v j with splitAt K j
  ... | inj₁ a = T.refl
  ... | inj₂ b = T.refl

  SW-nat : ∀ u v i → h (WA.SW u v i) T.≈ SWT (λ j → h (u j)) (λ j → h (v j)) i
  SW-nat u v i = T.trans (ET.uniq k2 (λ j → h (WA.ρ u v j)) (λ F → h (WA.ev u v F))
      (Comp.isRingHomomorphism T.trans (WA.ev-hom u v) h-hom)
      (λ a → T.trans (Hh.⟦⟧-cong (subst-embed k2 k3 (WA.ρ u v) a)) (h-φ a))
      (λ j → Hh.⟦⟧-cong (subst-var k2 k3 (WA.ρ u v) j)) (W2.S i))
    (ET.ev-ρ-cong k2 (ρT (λ j → h (u j)) (λ j → h (v j))) (λ j → h (WA.ρ u v j)) (λ j → T.sym (ρ-nat u v j)) (W2.S i))

  PW-nat : ∀ u v i → h (WA.PW u v i) T.≈ PWT (λ j → h (u j)) (λ j → h (v j)) i
  PW-nat u v i = T.trans (ET.uniq k2 (λ j → h (WA.ρ u v j)) (λ F → h (WA.ev u v F))
      (Comp.isRingHomomorphism T.trans (WA.ev-hom u v) h-hom)
      (λ a → T.trans (Hh.⟦⟧-cong (subst-embed k2 k3 (WA.ρ u v) a)) (h-φ a))
      (λ j → Hh.⟦⟧-cong (subst-var k2 k3 (WA.ρ u v) j)) (W2.P i))
    (ET.ev-ρ-cong k2 (ρT (λ j → h (u j)) (λ j → h (v j))) (λ j → h (WA.ρ u v j)) (λ j → T.sym (ρ-nat u v j)) (W2.P i))

------------------------------------------------------------------------
-- Dependence on the first K coordinates only.

open import Data.Nat.Base using (_<_)
open import Data.Fin.Properties using (toℕ<n)

SWT-cong : ∀ {u u′ v v′} → (∀ j → j < K → u j T.≈ u′ j) → (∀ j → j < K → v j T.≈ v′ j) → ∀ i → SWT u v i T.≈ SWT u′ v′ i
SWT-cong {u} {u′} {v} {v′} eu ev i = ET.ev-ρ-cong k2 (ρT u′ v′) (ρT u v) pw (W2.S i)
  where
  pw : ∀ j → ρT u v j T.≈ ρT u′ v′ j
  pw j with splitAt K j
  ... | inj₁ a = eu (toℕ a) (toℕ<n a)
  ... | inj₂ b = ev (toℕ b) (toℕ<n b)

PWT-cong : ∀ {u u′ v v′} → (∀ j → j < K → u j T.≈ u′ j) → (∀ j → j < K → v j T.≈ v′ j) → ∀ i → PWT u v i T.≈ PWT u′ v′ i
PWT-cong {u} {u′} {v} {v′} eu ev i = ET.ev-ρ-cong k2 (ρT u′ v′) (ρT u v) pw (W2.P i)
  where
  pw : ∀ j → ρT u v j T.≈ ρT u′ v′ j
  pw j with splitAt K j
  ... | inj₁ a = eu (toℕ a) (toℕ<n a)
  ... | inj₂ b = ev (toℕ b) (toℕ<n b)

------------------------------------------------------------------------
-- Universal sequences in ℤ[x,y,z] and their specialisation to (a,b,c).

open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_; fromℕ<)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; toℕ-fromℕ<)
open import Data.Nat.Properties using () renaming (_<?_ to _<?ⁿ_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)

module Specialise (a b c : ℕ → T.Carrier) where
  π : Fin k3 → T.Carrier
  π j = [ (λ s → [ (λ p → a (toℕ p)) , (λ p → b (toℕ p)) ]′ (splitAt K s)) , (λ p → c (toℕ p)) ]′ (splitAt k2 j)

  U V W : ℕ → B.Carrier
  U i with i <?ⁿ K
  ... | yes i<K = var ((fromℕ< i<K ↑ˡ K) ↑ˡ K)
  ... | no _ = B.0#
  V i with i <?ⁿ K
  ... | yes i<K = var ((K ↑ʳ fromℕ< i<K) ↑ˡ K)
  ... | no _ = B.0#
  W i with i <?ⁿ K
  ... | yes i<K = var (k2 ↑ʳ fromℕ< i<K)
  ... | no _ = B.0#

  h : B.Carrier → T.Carrier
  h F = ET.ev k3 F π

  h-hom : IsRingHomomorphism B.rawRing T.rawRing h
  h-hom = ET.ev-hom k3 π

  h-φ : ∀ x → h (embed k3 x) T.≈ φ x
  h-φ x = ET.ev-embed k3 x π

  open Nat h h-hom h-φ public

  hU : ∀ i → i < K → h (U i) T.≈ a i
  hU i i<K with i <?ⁿ K
  ... | yes i<K′ = T.trans (ET.ev-var ((fromℕ< i<K′ ↑ˡ K) ↑ˡ K) π)
      (T.reflexive (≡.trans (≡.cong [ (λ s → [ (λ p → a (toℕ p)) , (λ p → b (toℕ p)) ]′ (splitAt K s)) , (λ p → c (toℕ p)) ]′ (splitAt-↑ˡ k2 (fromℕ< i<K′ ↑ˡ K) K))
        (≡.trans (≡.cong [ (λ p → a (toℕ p)) , (λ p → b (toℕ p)) ]′ (splitAt-↑ˡ K (fromℕ< i<K′) K)) (≡.cong a (toℕ-fromℕ< i<K′)))))
  ... | no ¬ = ⊥-elim (¬ i<K)

  hV : ∀ i → i < K → h (V i) T.≈ b i
  hV i i<K with i <?ⁿ K
  ... | yes i<K′ = T.trans (ET.ev-var ((K ↑ʳ fromℕ< i<K′) ↑ˡ K) π)
      (T.reflexive (≡.trans (≡.cong [ (λ s → [ (λ p → a (toℕ p)) , (λ p → b (toℕ p)) ]′ (splitAt K s)) , (λ p → c (toℕ p)) ]′ (splitAt-↑ˡ k2 (K ↑ʳ fromℕ< i<K′) K))
        (≡.trans (≡.cong [ (λ p → a (toℕ p)) , (λ p → b (toℕ p)) ]′ (splitAt-↑ʳ K K (fromℕ< i<K′))) (≡.cong b (toℕ-fromℕ< i<K′)))))
  ... | no ¬ = ⊥-elim (¬ i<K)

  hW : ∀ i → i < K → h (W i) T.≈ c i
  hW i i<K with i <?ⁿ K
  ... | yes i<K′ = T.trans (ET.ev-var (k2 ↑ʳ fromℕ< i<K′) π)
      (T.reflexive (≡.trans (≡.cong [ (λ s → [ (λ p → a (toℕ p)) , (λ p → b (toℕ p)) ]′ (splitAt K s)) , (λ p → c (toℕ p)) ]′ (splitAt-↑ʳ k2 K (fromℕ< i<K′))) (≡.cong c (toℕ-fromℕ< i<K′))))
  ... | no ¬ = ⊥-elim (¬ i<K)

  -- Coordinates of h applied to a sum of universal sequences.
  hSW : ∀ u v u′ v′ → (∀ j → j < K → h (u j) T.≈ u′ j) → (∀ j → j < K → h (v j) T.≈ v′ j) →
    ∀ i → h (WA.SW u v i) T.≈ SWT u′ v′ i
  hSW u v u′ v′ eu ev i = T.trans (SW-nat u v i) (SWT-cong eu ev i)

  hPW : ∀ u v u′ v′ → (∀ j → j < K → h (u j) T.≈ u′ j) → (∀ j → j < K → h (v j) T.≈ v′ j) →
    ∀ i → h (WA.PW u v i) T.≈ PWT u′ v′ i
  hPW u v u′ v′ eu ev i = T.trans (PW-nat u v i) (PWT-cong eu ev i)

-- Associativity of truncated Witt addition over any ℤ-algebra T, coordinates i < K.
SWT-assoc : ∀ (a b c : ℕ → T.Carrier) i → i < K → SWT (SWT a b) c i T.≈ SWT a (SWT b c) i
SWT-assoc a b c i i<K = T.trans (T.sym left) (T.trans (HH.⟦⟧-cong (WA.SW-assoc U V W i i<K)) right)
  where
  open Specialise a b c
  module HH = IsRingHomomorphism h-hom
  UV = hSW U V a b hU hV
  VW = hSW V W b c hV hW
  left : h (WA.SW (WA.SW U V) W i) T.≈ SWT (SWT a b) c i
  left = hSW (WA.SW U V) W (SWT a b) c (λ j _ → UV j) hW i
  right : h (WA.SW U (WA.SW V W) i) T.≈ SWT a (SWT b c) i
  right = hSW U (WA.SW V W) a (SWT b c) hU (λ j _ → VW j) i

SWT-comm : ∀ (a b : ℕ → T.Carrier) i → i < K → SWT a b i T.≈ SWT b a i
SWT-comm a b i i<K = T.trans (T.sym (hSW U V a b hU hV i)) (T.trans (HH.⟦⟧-cong (WA.SW-comm U V i i<K)) (hSW V U b a hV hU i))
  where
  open Specialise a b b
  module HH = IsRingHomomorphism h-hom

PWT-assoc : ∀ (a b c : ℕ → T.Carrier) i → i < K → PWT (PWT a b) c i T.≈ PWT a (PWT b c) i
PWT-assoc a b c i i<K = T.trans (T.sym left) (T.trans (HH.⟦⟧-cong (WA.PW-assoc U V W i i<K)) right)
  where
  open Specialise a b c
  module HH = IsRingHomomorphism h-hom
  UV = hPW U V a b hU hV
  VW = hPW V W b c hV hW
  left = hPW (WA.PW U V) W (PWT a b) c (λ j _ → UV j) hW i
  right = hPW U (WA.PW V W) a (PWT b c) hU (λ j _ → VW j) i

PWT-comm : ∀ (a b : ℕ → T.Carrier) i → i < K → PWT a b i T.≈ PWT b a i
PWT-comm a b i i<K = T.trans (T.sym (hPW U V a b hU hV i)) (T.trans (HH.⟦⟧-cong (WA.PW-comm U V i i<K)) (hPW V U b a hV hU i))
  where
  open Specialise a b b
  module HH = IsRingHomomorphism h-hom

PWT-distrib : ∀ (a b c : ℕ → T.Carrier) i → i < K → PWT c (SWT a b) i T.≈ SWT (PWT c a) (PWT c b) i
PWT-distrib a b c i i<K = T.trans (T.sym left) (T.trans (HH.⟦⟧-cong (WA.PW-distrib U V W i i<K)) right)
  where
  open Specialise a b c
  module HH = IsRingHomomorphism h-hom
  UV = hSW U V a b hU hV
  left = hPW W (WA.SW U V) c (SWT a b) hW (λ j _ → UV j) i
  right = hSW (WA.PW W U) (WA.PW W V) (PWT c a) (PWT c b)
            (λ j j<K → hPW W U c a hW hU j) (λ j j<K → hPW W V c b hW hV j) i

------------------------------------------------------------------------
-- Units, annihilation and negation over T.

zeroT oneT : ℕ → T.Carrier
zeroT _ = T.0#
oneT ℕ.zero = T.1#
oneT (suc _) = T.0#

-- The negative of a: the image of the universal negative.
negT : (ℕ → T.Carrier) → ℕ → T.Carrier
negT a i = Specialise.h a a a (WA.negS (Specialise.U a a a) i)

private
  zero-img : ∀ a b c j → Specialise.h a b c (WA.zeroS j) T.≈ zeroT j
  zero-img a b c j = IsRingHomomorphism.0#-homo (Specialise.h-hom a b c)
  one-img : ∀ a b c j → Specialise.h a b c (WA.oneS j) T.≈ oneT j
  one-img a b c ℕ.zero = IsRingHomomorphism.1#-homo (Specialise.h-hom a b c)
  one-img a b c (suc j) = IsRingHomomorphism.0#-homo (Specialise.h-hom a b c)

SWT-zero : ∀ (a : ℕ → T.Carrier) i → i < K → SWT a zeroT i T.≈ a i
SWT-zero a i i<K = T.trans (T.sym (hSW U zeroS a zeroT hU (λ j _ → zero-img a a a j) i))
  (T.trans (HH.⟦⟧-cong (WA.SW-zero U i i<K)) (hU i i<K))
  where
  open Specialise a a a
  module HH = IsRingHomomorphism h-hom
  zeroS = WA.zeroS

PWT-one : ∀ (a : ℕ → T.Carrier) i → i < K → PWT a oneT i T.≈ a i
PWT-one a i i<K = T.trans (T.sym (hPW U oneS a oneT hU (λ j _ → one-img a a a j) i))
  (T.trans (HH.⟦⟧-cong (WA.PW-one U i i<K)) (hU i i<K))
  where
  open Specialise a a a
  module HH = IsRingHomomorphism h-hom
  oneS = WA.oneS

PWT-zero : ∀ (a : ℕ → T.Carrier) i → i < K → PWT a zeroT i T.≈ T.0#
PWT-zero a i i<K = T.trans (T.sym (hPW U zeroS a zeroT hU (λ j _ → zero-img a a a j) i))
  (T.trans (HH.⟦⟧-cong (WA.PW-zero U i i<K)) HH.0#-homo)
  where
  open Specialise a a a
  module HH = IsRingHomomorphism h-hom
  zeroS = WA.zeroS

SWT-neg : ∀ (a : ℕ → T.Carrier) i → i < K → SWT a (negT a) i T.≈ T.0#
SWT-neg a i i<K = T.trans (T.sym (hSW U (WA.negS U) a (negT a) hU (λ j _ → T.refl) i))
  (T.trans (HH.⟦⟧-cong (WA.SW-neg U i i<K)) HH.0#-homo)
  where
  open Specialise a a a
  module HH = IsRingHomomorphism h-hom
