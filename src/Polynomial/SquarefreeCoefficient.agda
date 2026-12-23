{-# OPTIONS --safe --without-K #-}
-- Coefficients of squarefree monomials in R[x₀,…,x_{n−1}].
--
-- For b ∈ {0,1}ⁿ let `sq n p b` be the coefficient of x^b = ∏_{b_i = 1} x_i in p ∈ Multi R n
-- (`Polynomial.MultilinearPoly.fromPoly`: the coefficient of x₀^{b₀}, then recursively in the remaining variables).
-- Laws, for every commutative ring R (`Polynomial.Multivariate.Multi`):
--   * `sq-cong`, `sq-0`, `sq-+` : sq is additive and respects equality of polynomials;
--   * `sq-const*`               : sq (a·p) b = a·sq p b for a constant a ∈ R;
--   * `sq-var*-true/false`      : sq (x_i·p) b = sq p (b with b_i := 0) if b_i = 1, and 0 if b_i = 0;
--   * `sq-monomial-self/other` : for a word K of pairwise distinct variables (`Distinct`), the monomial
--                                 x^K = x_{K₁}⋯x_{K_j} (`xK`) has squarefree coefficient 1 at b = supp K (the set of
--                                 letters of K) and 0 at every other b.
-- Hence, for a family c_K of constants over words of distinct variables whose supports are pairwise different, the
-- coefficient of x^{supp K₀} in Σ_K c_K x^K is c_{K₀}.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Chapter IV, §1 (monomials form a basis of R[x₁,…,x_n]).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.SquarefreeCoefficient {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Unit.Base using (⊤)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; _[_]≔_; replicate)
open import Data.Vec.Membership.Propositional using (_∈_; _∉_)
open import Data.Vec.Membership.Propositional using (_∈_; _∉_)
open import Data.Vec.Properties using (lookup∘update; lookup∘update′; []≔-idempotent; []≔-lookup; []≔-commutes; lookup-replicate)
open import Data.Vec.Membership.Propositional.Properties using ()
open import Data.Vec.Relation.Unary.Any using (here; there)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Polynomial.Multivariate R using (Multi; Poly; embed; var; ≈ᵐ)
open import Polynomial.MultilinearPoly R using (fromPoly)
import Polynomial.ListRing
import Data.List.Base as List
private module R = CommutativeRing R
private module M (n : ℕ) = CommutativeRing (Multi n)
private module L (n : ℕ) = Polynomial.ListRing (Multi n)

-- Equal polynomials have equal coefficients.
at′ : ∀ n {p q : Poly (suc n)} → ≈ᵐ (suc n) p q → ∀ t → ≈ᵐ n (L.coeff n p t) (L.coeff n q t)
at′ n e t = L._≈ₚ_.at {n} e t

-- The coefficient of the squarefree monomial x^b.
sq : ∀ n → Poly n → Vec Bool n → R.Carrier
sq n = fromPoly

------------------------------------------------------------------------
-- Additivity

sq-cong : ∀ n {p q : Poly n} → ≈ᵐ n p q → ∀ b → sq n p b R.≈ sq n q b
sq-cong zero e [] = e
sq-cong (suc n) e (false ∷ s) = sq-cong n (at′ n e 0) s
sq-cong (suc n) e (true ∷ s) = sq-cong n (at′ n e 1) s

sq-0 : ∀ n (b : Vec Bool n) → sq n (M.0# n) b R.≈ R.0#
sq-0 zero [] = R.refl
sq-0 (suc n) (false ∷ s) = sq-0 n s
sq-0 (suc n) (true ∷ s) = sq-0 n s

sq-+ : ∀ n (p q : Poly n) b → sq n (M._+_ n p q) b R.≈ sq n p b R.+ sq n q b
sq-+ zero p q [] = R.refl
sq-+ (suc n) p q (false ∷ s) = R.trans (sq-cong n (L.coeff-+ n p q 0) s) (sq-+ n _ _ s)
sq-+ (suc n) p q (true ∷ s) = R.trans (sq-cong n (L.coeff-+ n p q 1) s) (sq-+ n _ _ s)

------------------------------------------------------------------------
-- Multiplication by a constant

-- Coefficients of const e * p are e * coefficients of p.
coeff-const* : ∀ n (e : Poly n) (p : Poly (suc n)) t → ≈ᵐ n (L.coeff n (L._*ₚ_ n (e List.∷ List.[]) p) t) (M._*_ n e (L.coeff n p t))
coeff-const* n e p t = M.trans n (at′ n (M.trans (suc n) (L.*-comm n (e List.∷ List.[]) p) (L.*-const n p e)) t) (L.coeff-· n e p t)

sq-const* : ∀ n a (p : Poly n) b → sq n (M._*_ n (embed n a) p) b R.≈ a R.* sq n p b
sq-const* zero a p [] = R.refl
sq-const* (suc n) a p (false ∷ s) = R.trans (sq-cong n (coeff-const* n (embed n a) p 0) s) (sq-const* n a _ s)
sq-const* (suc n) a p (true ∷ s) = R.trans (sq-cong n (coeff-const* n (embed n a) p 1) s) (sq-const* n a _ s)

------------------------------------------------------------------------
-- Multiplication by a variable

-- sq (x_i · p) b: shift the exponent of x_i.
sq-var*-false : ∀ {n} (i : Fin n) (p : Poly n) (b : Vec Bool n) → lookup b i ≡ false → sq n (M._*_ n (var i) p) b R.≈ R.0#
sq-var*-false {suc n} fz p (false ∷ s) _ = R.trans (sq-cong n (at′ n (L.X-shift n p) 0) s) (sq-0 n s)
sq-var*-false {suc n} (fs j) p (false ∷ s) e = R.trans (sq-cong n (coeff-const* n (var j) p 0) s) (sq-var*-false j _ s e)
sq-var*-false {suc n} (fs j) p (true ∷ s) e = R.trans (sq-cong n (coeff-const* n (var j) p 1) s) (sq-var*-false j _ s e)

sq-var*-true : ∀ {n} (i : Fin n) (p : Poly n) (b : Vec Bool n) → lookup b i ≡ true →
  sq n (M._*_ n (var i) p) b R.≈ sq n p (b [ i ]≔ false)
sq-var*-true {suc n} fz p (true ∷ s) _ = sq-cong n (at′ n (L.X-shift n p) 1) s
sq-var*-true {suc n} (fs j) p (false ∷ s) e = R.trans (sq-cong n (coeff-const* n (var j) p 0) s) (sq-var*-true j _ s e)
sq-var*-true {suc n} (fs j) p (true ∷ s) e = R.trans (sq-cong n (coeff-const* n (var j) p 1) s) (sq-var*-true j _ s e)

------------------------------------------------------------------------
-- Monomials x^K of words of distinct variables

xK : ∀ {n j} → Vec (Fin n) j → Poly n
xK {n} [] = M.1# n
xK {n} (a ∷ K) = M._*_ n (var a) (xK K)

supp : ∀ {n j} → Vec (Fin n) j → Vec Bool n
supp {n} [] = replicate n false
supp (a ∷ K) = supp K [ a ]≔ true

Distinct : ∀ {n j} → Vec (Fin n) j → Set
Distinct [] = ⊤
Distinct (a ∷ K) = a ∉ K × Distinct K

supp-∉ : ∀ {n j} (a : Fin n) (K : Vec (Fin n) j) → a ∉ K → lookup (supp K) a ≡ false
supp-∉ a [] _ = lookup-replicate a false
supp-∉ a (c ∷ K) h = P.trans (lookup∘update′ (λ e → h (here e)) (supp K) true) (supp-∉ a K (λ m → h (there m)))

sq-one-self : ∀ n → sq n (M.1# n) (replicate n false) R.≈ R.1#
sq-one-self zero = R.refl
sq-one-self (suc n) = sq-one-self n

sq-one-other : ∀ n (b : Vec Bool n) → ¬ (b ≡ replicate n false) → sq n (M.1# n) b R.≈ R.0#
sq-one-other zero [] ne = ⊥-elim (ne P.refl)
sq-one-other (suc n) (false ∷ s) ne = sq-one-other n s (λ e → ne (P.cong (false ∷_) e))
sq-one-other (suc n) (true ∷ s) ne = sq-0 n s

private
  -- Setting then clearing a coordinate that was clear returns the vector.
  unset : ∀ {n} (v : Vec Bool n) (a : Fin n) → lookup v a ≡ false → (v [ a ]≔ true) [ a ]≔ false ≡ v
  unset v a e = P.trans ([]≔-idempotent {x = true} {y = false} v a) (P.trans (P.cong (v [ a ]≔_) (P.sym e)) ([]≔-lookup v a))

  -- Clearing a set coordinate and setting it again returns the vector.
  reset : ∀ {n} (v : Vec Bool n) (a : Fin n) → lookup v a ≡ true → v ≡ (v [ a ]≔ false) [ a ]≔ true
  reset v a e = P.sym (P.trans ([]≔-idempotent {x = false} {y = true} v a) (P.trans (P.cong (v [ a ]≔_) (P.sym e)) ([]≔-lookup v a)))

-- x^K has the single squarefree coefficient 1, at supp K.
sq-monomial-self : ∀ {n j} (K : Vec (Fin n) j) → Distinct K → sq _ (xK K) (supp K) R.≈ R.1#
sq-monomial-self {n} [] _ = sq-one-self n
sq-monomial-self (a ∷ K) (h , d) = R.trans (sq-var*-true a (xK K) (supp K [ a ]≔ true) (lookup∘update a (supp K) true))
  (P.subst (λ v → sq _ (xK K) v R.≈ R.1#) (P.sym (unset (supp K) a (supp-∉ a K h))) (sq-monomial-self K d))

sq-monomial-other : ∀ {n j} (K : Vec (Fin n) j) (b : Vec Bool n) → ¬ (b ≡ supp K) → sq _ (xK K) b R.≈ R.0#
sq-monomial-other {n} [] b ne = sq-one-other n b ne
sq-monomial-other (a ∷ K) b ne with lookup b a in eq
... | false = sq-var*-false a (xK K) b eq
... | true = R.trans (sq-var*-true a (xK K) b eq)
  (sq-monomial-other K (b [ a ]≔ false) (λ e → ne (P.trans (reset b a eq) (P.cong (_[ a ]≔ true) e))))
