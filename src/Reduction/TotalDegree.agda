{-# OPTIONS --safe --without-K #-}
-- Reduction does not increase total degree.
--   `TotLt n K F`: every monomial of F with total degree ≥ K has coefficient 0
--   (recursively: the coefficient of x₀^k has total degree < K ∸ k);
--   `reduceAt-tot`: reducing modulo G(xᵢ)^r (G monic over R) keeps TotLt K;
--   `reduceAll-tot`: so does the reduction in all variables.
-- Proof for the outer variable: expand F = Σₛ aₛ·x₀^s; the remainder is additive and
-- rem(aₛ·x₀^s) = aₛ·e(ρₛ), where ρₛ = rem(X^s) computed over R (`base-change`) has degree ≤ s.
open import Algebra.Bundles using (CommutativeRing)
module Reduction.TotalDegree {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_; map; length; replicate; _++_)
import Data.List.Properties as LP
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Reduction.LengthBound as LB
open import Polynomial.Multivariate R using (Multi; Poly; embed; embed-hom)
import Polynomial.ListRing as LR
import Polynomial.ListTaylor as LT
import Polynomial.UnitNodeVanishing as UV
import Polynomial.UnitNodeInterpolation as UI
import Polynomial.MixedRadixBasis as MRB
import Reduction.RemainderLaws as RL
import Reduction.PowerRemainder as PR
open import Reduction.Multivariate R using (reduceAt; Monic-lift; pow-embed; coeff-map; map-+; map-*)
open import Reduction.AllVariables R using (Divisor; reduceAll)
open import Reduction.AllVariablesLaws R using (reduceAll-0; reduceAll-cong)

private
  module Rg = CommutativeRing R
  module N (n : ℕ) = CommutativeRing (Multi n)
  module U = LR R

TotLt : ∀ n → ℕ → Poly n → Set ℓ
TotLt zero K a = K P.≡ 0 → a Rg.≈ Rg.0#
TotLt (suc n) K F = ∀ k → TotLt n (K ∸ k) (LR.coeff (Multi n) F k)

Tot-cong : ∀ {n K F G} → N._≈_ n F G → TotLt n K F → TotLt n K G
Tot-cong {zero} e t z = Rg.trans (Rg.sym e) (t z)
Tot-cong {suc n} e t k = Tot-cong {n} (M.at e k) (t k)
  where module M = LR (Multi n)

Tot-0 : ∀ {n K} → TotLt n K (N.0# n)
Tot-0 {zero} _ = Rg.refl
Tot-0 {suc n} k = Tot-0 {n}

Tot-+ : ∀ {n K F G} → TotLt n K F → TotLt n K G → TotLt n K (N._+_ n F G)
Tot-+ {zero} f g z = Rg.trans (Rg.+-cong (f z) (g z)) (Rg.+-identityʳ Rg.0#)
Tot-+ {suc n} {K} {F} {G} f g k = Tot-cong {n} (N.sym n (LR.coeff-+ (Multi n) F G k)) (Tot-+ {n} (f k) (g k))

Tot-mono : ∀ {n K K′ F} → K ≤ K′ → TotLt n K F → TotLt n K′ F
Tot-mono {zero} z≤n t P.refl = t P.refl
Tot-mono {suc n} {K} {K′} le t k = Tot-mono {n} (NP.∸-monoˡ-≤ k le) (t k)

-- Multiplying by a constant of R keeps the bound.
Tot-e : ∀ {n K F} a → TotLt n K F → TotLt n K (N._*_ n (embed n a) F)
Tot-e {zero} a t z = Rg.trans (Rg.*-cong Rg.refl (t z)) (Rg.zeroʳ a)
Tot-e {suc n} {K} {F} a t k =
  Tot-cong {n} (N.sym n (N.trans n (MM.at (const-· (embed n a) F) k) (MM.coeff-· (embed n a) F k)))
    (Tot-e {n} a (t k))
  where
  module MM = LR (Multi n)
  const-· : ∀ e p → (MM.const e MM.*ₚ p) MM.≈ₚ (e MM.· p)
  const-· e p = MM.≈-trans (MM.*-comm (MM.const e) p) (MM.*-const p e)

-- Coefficientwise maps that keep the bound keep it on Multi (suc n).
Tot-map : ∀ {n} (φ : Poly n → Poly n) → N._≈_ n (φ (N.0# n)) (N.0# n) →
  (∀ {K F} → TotLt n K F → TotLt n K (φ F)) → ∀ {K F} → TotLt (suc n) K F → TotLt (suc n) K (map φ F)
Tot-map {n} φ φ0 pres {K} {F} t k = Tot-cong {n} (N.sym n (cm F k)) (pres (t k))
  where
  cm : ∀ F k → N._≈_ n (LR.coeff (Multi n) (map φ F) k) (φ (LR.coeff (Multi n) F k))
  cm [] k = N.sym n φ0
  cm (x ∷ F) zero = N.refl n
  cm (x ∷ F) (suc k) = cm F k

module Outer {d : ℕ} (G : List Rg.Carrier) (monicG : MRB.Monic R d G) (r : ℕ) {n : ℕ} where
  private
    module M = LR (Multi n)
    module K = N n
    open IsRingHomomorphism (embed-hom n) using (0#-homo; 1#-homo; ⟦⟧-cong)
    e = embed n
    G′ = map e G
    m′ = Monic-lift {n} monicG
    rem : Poly (suc n) → Poly (suc n)
    rem = PR.remainder (Multi n) G′ m′ r
    remR : List Rg.Carrier → List Rg.Carrier
    remR = PR.remainder R G monicG r
    module LM = RL (Multi n)
    module LRg = RL R

    map-e-cong : ∀ {p q} → p U.≈ₚ q → map e p M.≈ₚ map e q
    map-e-cong {p} {q} eq = M.coeffs λ k → K.trans (coeff-map {n} p k) (K.trans (⟦⟧-cong (U.at eq k)) (K.sym (coeff-map {n} q k)))

  -- The remainder commutes with the base change R → Multi n.
  base-change : ∀ P → rem (map e P) M.≈ₚ map e (remR P)
  base-change P =
    M.≈-trans (LM.remainder-cong G′ m′ r
      (M.≈-trans (map-e-cong (PR.power-ideal R G monicG r P))
      (M.≈-trans (map-+ (PR.quotient R G monicG r P U.*ₚ LT.pow R G r) (remR P))
                 (M.+-cong {p = map e (PR.quotient R G monicG r P U.*ₚ LT.pow R G r)}
                    (M.≈-trans (map-* (PR.quotient R G monicG r P) (LT.pow R G r))
                               (M.*-congʳ (map e (PR.quotient R G monicG r P)) (M.≈-sym (pow-embed G r))))
                    M.≈-refl))))
    (M.≈-trans (LM.remainder-+ G′ m′ r (map e (PR.quotient R G monicG r P) M.*ₚ LT.pow (Multi n) G′ r) (map e (remR P)))
    (M.+-cong {p = rem (map e (PR.quotient R G monicG r P) M.*ₚ LT.pow (Multi n) G′ r)}
       (LM.remainder-kill G′ m′ r (map e (PR.quotient R G monicG r P)))
       (LM.remainder-idem G′ m′ r ltP)))
    where
    ltP : UV.Lt (Multi n) (r ℕ.* d) (map e (remR P))
    ltP = P.subst (λ k → UV.Lt (Multi n) k (map e (remR P)))
            (P.trans (LP.length-map e (remR P)) (PR.power-bounded R G monicG r P)) (LB.Lt-length (Multi n) (map e (remR P)))

  -- X^s over R and its remainder, of degree ≤ s.
  mono : ℕ → List Rg.Carrier
  mono s = replicate s Rg.0# ++ (Rg.1# ∷ [])

  private
    Lt-mono : ∀ s → UV.Lt R (suc s) (mono s)
    Lt-mono zero (suc i) (s≤s z≤n) = Rg.refl
    Lt-mono (suc s) (suc i) (s≤s le) = Lt-mono s i le

    ρ-deg : ∀ s → UV.Lt R (suc s) (remR (mono s))
    ρ-deg s with suc s NP.≤? r ℕ.* d
    ... | yes le = UI.Lt-cong R {p = mono s} {q = remR (mono s)} (U.≈-sym (LRg.remainder-idem G monicG r (UI.Lt-mono R {p = mono s} le (Lt-mono s)))) (Lt-mono s)
    ... | no gt = UI.Lt-mono R {p = remR (mono s)} (NP.<⇒≤ (NP.≰⇒> gt))
                    (P.subst (λ k → UV.Lt R k (remR (mono s))) (PR.power-bounded R G monicG r (mono s)) (LB.Lt-length R (remR (mono s))))

    zeros : ℕ → Poly (suc n)
    zeros s = replicate s K.0#

    -- a·x₀^s as a scalar multiple of the base-changed X^s.
    monomial : ∀ s a → (zeros s ++ (a ∷ [])) M.≈ₚ (a M.· map e (mono s))
    monomial zero a = M.cons-cong (K.sym (K.trans (K.*-cong K.refl 1#-homo) (K.*-identityʳ a))) M.≈-refl
    monomial (suc s) a = M.cons-cong (K.sym (K.trans (K.*-cong K.refl 0#-homo) (K.zeroʳ a))) (monomial s a)

    split : ∀ s a F → (zeros s ++ (a ∷ F)) M.≈ₚ ((zeros s ++ (a ∷ [])) M.+ₚ (zeros (suc s) ++ F))
    split zero a F = M.cons-cong (K.sym (K.+-identityʳ a)) M.≈-refl
    split (suc s) a F = M.cons-cong (K.sym (K.+-identityˡ K.0#)) (split s a F)

    zeros-0 : ∀ s → zeros s M.≈ₚ []
    zeros-0 zero = M.≈-refl
    zeros-0 (suc s) = M.coeffs λ { zero → K.refl ; (suc k) → M.at (zeros-0 s) k }

    -- The bound for a·e(ρ) with ρ of degree ≤ s and a of total degree < K ∸ s.
    scaled : ∀ {K} s a → TotLt n (K ∸ s) a → TotLt (suc n) K (a M.· map e (remR (mono s)))
    scaled {K} s a t j with j NP.≤? s
    ... | yes le = Tot-cong {n} (K.sym (K.trans (M.coeff-· a (map e (remR (mono s))) j)
                                 (K.trans (K.*-cong K.refl (coeff-map {n} (remR (mono s)) j)) (K.*-comm a _))))
                     (Tot-e {n} (U.coeff (remR (mono s)) j) (Tot-mono {n} (NP.∸-mono {K} {K} NP.≤-refl le) t))
    ... | no gt = Tot-cong {n} (K.sym (K.trans (M.coeff-· a (map e (remR (mono s))) j)
                                (K.trans (K.*-cong K.refl (K.trans (coeff-map {n} (remR (mono s)) j)
                                   (K.trans (⟦⟧-cong (ρ-deg s j (NP.≰⇒> gt))) 0#-homo))) (K.zeroʳ a))))
                    (Tot-0 {n})

    main : ∀ {K} s F → (∀ k → TotLt n (K ∸ (s ℕ.+ k)) (M.coeff F k)) → TotLt (suc n) K (rem (zeros s ++ F))
    main {K} s [] t = Tot-cong {suc n} (M.≈-sym (M.≈-trans (LM.remainder-cong G′ m′ r (M.≈-trans (P.subst (λ z → z M.≈ₚ zeros s) (P.sym (LP.++-identityʳ (zeros s))) M.≈-refl) (zeros-0 s)))
                                                     (LM.remainder-idem G′ m′ r {[]} (λ _ _ → K.refl))))
                        (Tot-0 {suc n})
    main {K} s (a ∷ F) t =
      Tot-cong {suc n} (M.≈-sym (M.≈-trans (LM.remainder-cong G′ m′ r (split s a F))
                                  (LM.remainder-+ G′ m′ r (zeros s ++ (a ∷ [])) (zeros (suc s) ++ F))))
        (Tot-+ {suc n} {K} {rem (zeros s ++ (a ∷ []))} {rem (zeros (suc s) ++ F)}
           (Tot-cong {suc n} (M.≈-sym (M.≈-trans (LM.remainder-cong G′ m′ r (monomial s a))
                                       (M.≈-trans (LM.remainder-· G′ m′ r a (map e (mono s)))
                                                  (M.·-cong K.refl (base-change (mono s))))))
              (scaled s a (P.subst (λ z → TotLt n (K ∸ z) a) (NP.+-identityʳ s) (t 0))))
           (main (suc s) F (λ k → P.subst (λ z → TotLt n (K ∸ z) (M.coeff F k)) (NP.+-suc s k) (t (suc k)))))

  outer-tot : ∀ {K F} → TotLt (suc n) K F → TotLt (suc n) K (rem F)
  outer-tot {K} {F} t = main 0 F t

reduceAt-0 : ∀ {d} (G : List Rg.Carrier) (monicG : MRB.Monic R d G) r {n} (i : Fin n) →
  N._≈_ n (reduceAt G monicG r i (N.0# n)) (N.0# n)
reduceAt-0 G monicG r {suc n} fz = RL.remainder-idem (Multi n) (map (embed n) G) (Monic-lift monicG) r {[]} (λ _ _ → N.refl n)
reduceAt-0 G monicG r {suc n} (fs i) = LR.≈-refl (Multi n)

reduceAt-tot : ∀ {d} (G : List Rg.Carrier) (monicG : MRB.Monic R d G) r {n} (i : Fin n) {K F} →
  TotLt n K F → TotLt n K (reduceAt G monicG r i F)
reduceAt-tot G monicG r {suc n} fz {K} {F} t = Outer.outer-tot G monicG r {n} {K} {F} t
reduceAt-tot G monicG r {suc n} (fs i) {K} {F} t =
  Tot-map {n} (reduceAt G monicG r i) (reduceAt-0 G monicG r i) (λ {K′} {F′} → reduceAt-tot G monicG r i {K′} {F′}) {K} {F} t

reduceAll-tot : ∀ {n} (Ds : Vec Divisor n) {K F} → TotLt n K F → TotLt n K (reduceAll Ds F)
reduceAll-tot [] t = t
reduceAll-tot {suc n} (D ∷ Ds) {K} {F} t =
  Tot-map {n} (reduceAll Ds) (reduceAll-0 Ds) (λ {K′} {F′} → reduceAll-tot Ds {K′} {F′}) {K} {reduceAt (Divisor.G D) (Divisor.monic D) (Divisor.r D) {suc n} fz F}
    (reduceAt-tot (Divisor.G D) (Divisor.monic D) (Divisor.r D) {suc n} fz {K} {F} t)
