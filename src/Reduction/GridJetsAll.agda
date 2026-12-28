{-# OPTIONS --safe --without-K #-}
-- Multivariate Hasse jets are preserved by the reduction modulo I = (G₀(x₀)^r₀, …),
-- Gᵢ = Π_{a∈Sᵢ}(X − a) a product of linear factors over a node list Sᵢ.
--   `Jet p ks F`: the Hasse jet of F of order (k₀,…,k_{n−1}) at the point p (x₀ outermost);
--   `jet-reduceAll`: if pᵢ ∈ Sᵢ and kᵢ < rᵢ for every i, then Jet p ks (reduceAll F) = Jet p ks F.
-- Proof: Jet is additive, F − reduceAll F = Σᵢ Qᵢ·Gᵢ(xᵢ)^rᵢ (`idealAll`), and each term has zero jet:
-- in its own variable by `Reduction.GridJets.multiple-jet` over the coefficient ring, in the others
-- because Gᵢ(xᵢ)^rᵢ is a constant there.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.GridJetsAll {c ℓ} (R : CommutativeRing c ℓ) where

open import Level using (Lift; _⊔_)
open import Data.Unit.Base using (⊤)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base as V using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (_×_; _,_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Polynomial.Multivariate R using (Multi; Poly; embed; embed-hom)
import Polynomial.ListRing as LR
import Polynomial.ListTaylor as LT
import Polynomial.UnitNodeInterpolation as UI
import Reduction.GridJets as GJ
open import Reduction.Multivariate R using (liftAt; pow-embed; map-*)
open import Reduction.AllVariables R

private
  module Rg = CommutativeRing R
  module N (n : ℕ) = CommutativeRing (Multi n)

-- A grid in one variable: nodes S and multiplicity r; its divisor is (Π_{a∈S}(X − a))^r.
Grid : Set c
Grid = List Rg.Carrier × ℕ

toDiv : Grid → Divisor
toDiv (S , r) = divisor (UI.Bprod R S) (GJ.Bprod-monic R S) r

Jet : ∀ {n} → Vec Rg.Carrier n → Vec ℕ n → Poly n → Rg.Carrier
Jet [] [] a = a
Jet {suc n} (a ∷ p) (k ∷ ks) F = Jet p ks (LR.coeff (Multi n) (LT.taylor (Multi n) (embed n a) F) k)

-- pᵢ ∈ Sᵢ and kᵢ < rᵢ for every i.
Adm : ∀ {n} → Vec Grid n → Vec Rg.Carrier n → Vec ℕ n → Set (c ⊔ ℓ)
Adm [] [] [] = Lift _ ⊤
Adm ((S , r) ∷ gs) (a ∷ p) (k ∷ ks) = Any (a Rg.≈_) S × k < r × Adm gs p ks

Jet-cong : ∀ {n} (p : Vec Rg.Carrier n) ks {F G} → N._≈_ n F G → Jet p ks F Rg.≈ Jet p ks G
Jet-cong [] [] e = e
Jet-cong {suc n} (a ∷ p) (k ∷ ks) e = Jet-cong p ks (M.at (LT.compose-cong (Multi n) (LT.plus (Multi n) (embed n a)) e) k)
  where module M = LR (Multi n)

Jet-0 : ∀ {n} (p : Vec Rg.Carrier n) ks → Jet p ks (N.0# n) Rg.≈ Rg.0#
Jet-0 [] [] = Rg.refl
Jet-0 {suc n} (a ∷ p) (k ∷ ks) = Jet-0 p ks

Jet-+ : ∀ {n} (p : Vec Rg.Carrier n) ks F G → Jet p ks (N._+_ n F G) Rg.≈ (Jet p ks F Rg.+ Jet p ks G)
Jet-+ [] [] F G = Rg.refl
Jet-+ {suc n} (a ∷ p) (k ∷ ks) F G =
  Rg.trans (Jet-cong p ks (N.trans n (M.at (LT.compose-+ (Multi n) F G g) k) (M.coeff-+ (LT.taylor (Multi n) (embed n a) F) (LT.taylor (Multi n) (embed n a) G) k)))
           (Jet-+ p ks _ _)
  where
  module M = LR (Multi n)
  g = LT.plus (Multi n) (embed n a)

private
  module Base {n : ℕ} where
    module M = LR (Multi n)
    module K = N n
    open IsRingHomomorphism (embed-hom n) using (1#-homo; -‿homo; ⟦⟧-cong)
    e = embed n

    Bprod-embed : ∀ S → UI.Bprod (Multi n) (map e S) M.≈ₚ map e (UI.Bprod R S)
    Bprod-embed [] = M.cons-cong (K.sym 1#-homo) M.≈-refl
    Bprod-embed (b ∷ S) = M.≈-trans (M.*-congʳ (LT.minus (Multi n) (e b)) (Bprod-embed S))
      (M.≈-trans (M.*-comm (LT.minus (Multi n) (e b)) (map e (UI.Bprod R S)))
      (M.≈-trans (M.*-congʳ (map e (UI.Bprod R S)) (M.cons-cong (K.sym (-‿homo b)) (M.cons-cong (K.sym 1#-homo) M.≈-refl)))
      (M.≈-trans (M.*-comm (map e (UI.Bprod R S)) (map e (LT.minus R b))) (M.≈-sym (map-* (LT.minus R b) (UI.Bprod R S))))))

    pow-cong : ∀ {p q} → p M.≈ₚ q → ∀ r → LT.pow (Multi n) p r M.≈ₚ LT.pow (Multi n) q r
    pow-cong eq zero = M.≈-refl
    pow-cong {p} {q} eq (suc r) = M.≈-trans (M.*-congʳ p (pow-cong eq r))
      (M.≈-trans (M.*-comm p _) (M.≈-trans (M.*-congʳ (LT.pow (Multi n) q r) eq) (M.*-comm _ q)))

    any-map : ∀ {a S} → Any (a Rg.≈_) S → Any (e a K.≈_) (map e S)
    any-map (here x) = here (⟦⟧-cong x)
    any-map (there x) = there (any-map x)

-- Each generator multiple Q·Gᵢ(xᵢ)^rᵢ has zero admissible jets.
jet-kill : ∀ {n} (gs : Vec Grid n) (i : Fin n) Q (p : Vec Rg.Carrier n) ks → Adm gs p ks →
  Jet p ks (N._*_ n Q (liftAt i (Divisor.power (V.lookup (V.map toDiv gs) i)))) Rg.≈ Rg.0#
jet-kill {suc n} ((S , r) ∷ gs) fz Q (a ∷ p) (k ∷ ks) (a∈ , k<r , _) =
  Rg.trans (Jet-cong p ks
    (K.trans (M.at (LT.compose-cong (Multi n) (LT.plus (Multi n) (e a))
                (M.*-congʳ Q (M.≈-sym (M.≈-trans (pow-cong (Bprod-embed S) r) (pow-embed (UI.Bprod R S) r))))) k)
             (GJ.multiple-jet (Multi n) (map e S) r (e a) (any-map a∈) Q k k<r)))
    (Jet-0 p ks)
  where open Base {n}
jet-kill {suc n} ((S , r) ∷ gs) (fs j) Q (a ∷ p) (k ∷ ks) (_ , _ , adm) =
  Rg.trans (Jet-cong p ks
    (K.trans (M.at (M.≈-trans (LT.compose-* (Multi n) Q (M.const g) pl)
                 (M.≈-trans (M.*-congʳ (LT.taylor (Multi n) (e a) Q) (LT.compose-const (Multi n) g pl))
                            (M.*-const (LT.taylor (Multi n) (e a) Q) g))) k)
    (K.trans (M.coeff-· g (LT.taylor (Multi n) (e a) Q) k) (K.*-comm g _))))
    (jet-kill gs j (M.coeff (LT.taylor (Multi n) (e a) Q) k) p ks adm)
  where
  open Base {n}
  pl = LT.plus (Multi n) (e a)
  g = liftAt j (Divisor.power (V.lookup (V.map toDiv gs) j))

jet-reduceAll : ∀ {n} (gs : Vec Grid n) (p : Vec Rg.Carrier n) ks → Adm gs p ks → ∀ F →
  Jet p ks (reduceAll (V.map toDiv gs) F) Rg.≈ Jet p ks F
jet-reduceAll {n} gs p ks adm F = Rg.sym
  (Rg.trans (Jet-cong p ks (idealAll Ds F))
  (Rg.trans (Jet-+ p ks (combo Ds (quotients Ds F)) (reduceAll Ds F))
  (Rg.trans (Rg.+-cong (sum (λ j → N._*_ n (quotients Ds F j) (liftAt j (Divisor.power (V.lookup Ds j))))
                          (λ j → jet-kill gs j (quotients Ds F j) p ks adm)) Rg.refl)
            (Rg.+-identityˡ _))))
  where
  Ds = V.map toDiv gs
  sum : ∀ {m} (f : Fin m → Poly n) → (∀ j → Jet p ks (f j) Rg.≈ Rg.0#) → Jet p ks (sumF {n} f) Rg.≈ Rg.0#
  sum {zero} f z = Jet-0 p ks
  sum {suc m} f z = Rg.trans (Jet-+ p ks (f fz) (sumF {n} (λ j → f (fs j))))
    (Rg.trans (Rg.+-cong (z fz) (sum (λ j → f (fs j)) (λ j → z (fs j)))) (Rg.+-identityˡ Rg.0#))
