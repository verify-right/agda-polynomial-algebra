{-# OPTIONS --safe --without-K #-}
-- Canonical remainder modulo a monic polynomial over any commutative ring.
-- A monic H of degree p is given by its lower coefficients h : Vec R p (H = h₀ + ⋯ + h_{p−1}X^{p−1} + X^p).
-- For a dividend w with n coefficients, `reduce h w` is the remainder (p coefficients, so deg < p by its type) of
-- `Polynomial.Monic.divide` (agda-polynomial-algebra). Results:
--   * `witness`: q·H + reduce h w = w (explicit quotient q = `Polynomial.Monic.quotient`);
--   * `unique`: any q′·H + r′ = w with r′ of length p has r′ = reduce h w;
--   * `idempotent`: a vector that is already bounded is its own remainder;
--   * `additive`, `homogeneous`: reduction is R-linear.
-- Vectors list coefficients lowest degree first; `pad` appends p zeros (the length bookkeeping of `reconstruct`).
open import Algebra.Bundles using (CommutativeRing)
module Reduction.Univariate {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; replicate; zipWith; map; head; tail)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using ([]; _∷_)
open import Relation.Binary.Reasoning.Setoid setoid
import Polynomial.Monic R as M
open M using (_≋_; ≋-refl; ≋-sym; ≋-trans; zeros; compose; restore; quotient; remainder)

reduce : ∀ {p n} → Vec Carrier p → Vec Carrier n → Vec Carrier p
reduce = remainder

pad : ∀ {n} p → Vec Carrier n → Vec Carrier (n ℕ.+ p)
pad p w = w ++ zeros p

witness : ∀ {p n} (h : Vec Carrier p) (w : Vec Carrier n) → compose h (quotient h w) (reduce h w) ≋ pad p w
witness = M.reconstruct

unique : ∀ {p n} (h : Vec Carrier p) (w : Vec Carrier n) (q′ : Vec Carrier n) (r′ : Vec Carrier p) →
  compose h q′ r′ ≋ pad p w → r′ ≋ reduce h w
unique h w q′ r′ e = proj₂ (M.unique h q′ (quotient h w) r′ (reduce h w) (≋-trans e (≋-sym (witness h w))))

------------------------------------------------------------------------
-- Idempotence: a zero quotient composes to the remainder followed by zeros.

private
  open import Data.Vec.Base using (_∷ʳ_; toList)
  import Data.List.Base as L
  import Relation.Binary.PropositionalEquality as P

  restore-zero : ∀ {p} (h : Vec Carrier p) (r : Vec Carrier p) → restore h 0# r ≋ (r ∷ʳ 0#)
  restore-zero [] [] = refl ∷ []
  restore-zero (g ∷ gs) (x ∷ xs) = trans (+-cong refl (zeroˡ g)) (+-identityʳ x) ∷ restore-zero gs xs

  shiftZ : ∀ n {p} → Vec Carrier p → Vec Carrier (n ℕ.+ p)
  shiftZ zero r = r
  shiftZ (suc n) [] = 0# ∷ shiftZ n []
  shiftZ (suc n) (x ∷ xs) = x ∷ shiftZ n (xs ∷ʳ 0#)

  compose-zero : ∀ n {p} (h : Vec Carrier p) (r : Vec Carrier p) → compose h (zeros n) r ≋ shiftZ n r
  compose-zero zero h r = ≋-refl
  compose-zero (suc n) [] [] = refl ∷ compose-zero n [] []
  compose-zero (suc n) (g ∷ gs) (x ∷ xs) =
    M.headᵖ e ∷ ≋-trans (M.compose-cong (g ∷ gs) ≋-refl (M.tailᵖ e)) (compose-zero n (g ∷ gs) (xs ∷ʳ 0#))
    where e = restore-zero (g ∷ gs) (x ∷ xs)

  shiftZ-list : ∀ n {p} (r : Vec Carrier p) → toList (shiftZ n r) P.≡ toList r L.++ L.replicate n 0#
  shiftZ-list zero r = P.sym (Data.List.Properties.++-identityʳ (toList r))
    where import Data.List.Properties
  shiftZ-list (suc n) [] = P.cong (0# L.∷_) (shiftZ-list n [])
  shiftZ-list (suc n) (x ∷ xs) = P.cong (x L.∷_) (P.trans (shiftZ-list n (xs ∷ʳ 0#))
    (P.trans (P.cong (L._++ L.replicate n 0#) (Data.Vec.Properties.toList-∷ʳ 0# xs))
      (Data.List.Properties.++-assoc (toList xs) (0# L.∷ L.[]) (L.replicate n 0#))))
    where import Data.List.Properties; import Data.Vec.Properties

  shiftZ-pad : ∀ {p} (r : Vec Carrier p) → shiftZ p r P.≡ pad p r
  shiftZ-pad {p} r = P.trans (P.sym (Data.Vec.Relation.Binary.Equality.Cast.cast-is-id P.refl (shiftZ p r)))
    (Data.Vec.Properties.toList-injective P.refl (shiftZ p r) (pad p r)
      (P.trans (shiftZ-list p r) (P.sym (P.trans (Data.Vec.Properties.toList-++ r (zeros p))
        (P.cong (toList r L.++_) (Data.Vec.Properties.toList-replicate p 0#))))))
    where import Data.Vec.Properties; import Data.Vec.Relation.Binary.Equality.Cast

idempotent : ∀ {p} (h : Vec Carrier p) (r : Vec Carrier p) → reduce h r ≋ r
idempotent {p} h r = ≋-sym (unique h r (zeros p) r
  (≋-trans (compose-zero p h r) (P.subst (shiftZ p r ≋_) (shiftZ-pad r) ≋-refl)))

------------------------------------------------------------------------
-- Linearity.

_⊕_ : ∀ {n} → Vec Carrier n → Vec Carrier n → Vec Carrier n
_⊕_ = zipWith _+_

_⊙_ : ∀ {n} → Carrier → Vec Carrier n → Vec Carrier n
k ⊙ v = map (k *_) v

⊕-cong : ∀ {n} {u u′ v v′ : Vec Carrier n} → u ≋ u′ → v ≋ v′ → (u ⊕ v) ≋ (u′ ⊕ v′)
⊕-cong [] [] = []
⊕-cong (x ∷ xs) (y ∷ ys) = +-cong x y ∷ ⊕-cong xs ys

⊙-cong : ∀ {n} k {u v : Vec Carrier n} → u ≋ v → (k ⊙ u) ≋ (k ⊙ v)
⊙-cong k [] = []
⊙-cong k (x ∷ xs) = *-cong refl x ∷ ⊙-cong k xs

private
  swap4 : ∀ a b c d → (a + b) + (c + d) ≈ (a + c) + (b + d)
  swap4 a b c d = begin
    (a + b) + (c + d) ≈⟨ +-assoc a b (c + d) ⟩
    a + (b + (c + d)) ≈⟨ +-cong refl (sym (+-assoc b c d)) ⟩
    a + ((b + c) + d) ≈⟨ +-cong refl (+-cong (+-comm b c) refl) ⟩
    a + ((c + b) + d) ≈⟨ +-cong refl (+-assoc c b d) ⟩
    a + (c + (b + d)) ≈⟨ sym (+-assoc a c (b + d)) ⟩
    (a + c) + (b + d) ∎

  restore-add : ∀ {p} (h : Vec Carrier p) a a′ (r r′ : Vec Carrier p) →
    restore h (a + a′) (r ⊕ r′) ≋ (restore h a r ⊕ restore h a′ r′)
  restore-add [] a a′ [] [] = refl ∷ []
  restore-add (g ∷ gs) a a′ (x ∷ xs) (x′ ∷ xs′) =
    trans (+-cong refl (distribʳ g a a′)) (swap4 x x′ (a * g) (a′ * g)) ∷ restore-add gs a a′ xs xs′

  compose-add : ∀ {p n} (h : Vec Carrier p) (q q′ : Vec Carrier n) (r r′ : Vec Carrier p) →
    compose h (q ⊕ q′) (r ⊕ r′) ≋ (compose h q r ⊕ compose h q′ r′)
  compose-add h [] [] r r′ = ≋-refl
  compose-add {p} h (a ∷ q) (a′ ∷ q′) r r′ =
    hd e ∷ ≋-trans (M.compose-cong h ≋-refl (tl e)) (compose-add h q q′ (tail (restore h a r)) (tail (restore h a′ r′)))
    where
    e = restore-add h a a′ r r′
    hd : ∀ {k} {u v w : Vec Carrier (suc k)} → u ≋ (v ⊕ w) → head u ≈ head v + head w
    hd {v = _ ∷ _} {_ ∷ _} (x ∷ _) = x
    tl : ∀ {k} {u v w : Vec Carrier (suc k)} → u ≋ (v ⊕ w) → tail u ≋ (tail v ⊕ tail w)
    tl {v = _ ∷ _} {_ ∷ _} (_ ∷ xs) = xs

  pad-add : ∀ {n} p (w w′ : Vec Carrier n) → pad p (w ⊕ w′) ≋ (pad p w ⊕ pad p w′)
  pad-add p [] [] = zs p
    where
    zs : ∀ k → zeros k ≋ (zeros k ⊕ zeros k)
    zs zero = []
    zs (suc k) = sym (+-identityʳ 0#) ∷ zs k
  pad-add p (x ∷ w) (x′ ∷ w′) = refl ∷ pad-add p w w′

additive : ∀ {p n} (h : Vec Carrier p) (w w′ : Vec Carrier n) → reduce h (w ⊕ w′) ≋ (reduce h w ⊕ reduce h w′)
additive {p} h w w′ = ≋-sym (unique h (w ⊕ w′) (quotient h w ⊕ quotient h w′) (reduce h w ⊕ reduce h w′)
  (≋-trans (compose-add h (quotient h w) (quotient h w′) (reduce h w) (reduce h w′)) (≋-trans (⊕-cong (witness h w) (witness h w′)) (≋-sym (pad-add p w w′)))))

private
  restore-scale : ∀ {p} (h : Vec Carrier p) k a (r : Vec Carrier p) → restore h (k * a) (k ⊙ r) ≋ (k ⊙ restore h a r)
  restore-scale [] k a [] = refl ∷ []
  restore-scale (g ∷ gs) k a (x ∷ xs) =
    trans (+-cong refl (*-assoc k a g)) (sym (distribˡ k x (a * g))) ∷ restore-scale gs k a xs

  compose-scale : ∀ {p n} (h : Vec Carrier p) k (q : Vec Carrier n) (r : Vec Carrier p) →
    compose h (k ⊙ q) (k ⊙ r) ≋ (k ⊙ compose h q r)
  compose-scale h k [] r = ≋-refl
  compose-scale h k (a ∷ q) r =
    hd e ∷ ≋-trans (M.compose-cong h ≋-refl (tl e)) (compose-scale h k q (tail (restore h a r)))
    where
    e = restore-scale h k a r
    hd : ∀ {m} {u v : Vec Carrier (suc m)} → u ≋ (k ⊙ v) → head u ≈ k * head v
    hd {v = _ ∷ _} (x ∷ _) = x
    tl : ∀ {m} {u v : Vec Carrier (suc m)} → u ≋ (k ⊙ v) → tail u ≋ (k ⊙ tail v)
    tl {v = _ ∷ _} (_ ∷ xs) = xs

  pad-scale : ∀ {n} p k (w : Vec Carrier n) → pad p (k ⊙ w) ≋ (k ⊙ pad p w)
  pad-scale p k [] = zs p
    where
    zs : ∀ m → zeros m ≋ (k ⊙ zeros m)
    zs zero = []
    zs (suc m) = sym (zeroʳ k) ∷ zs m
  pad-scale p k (x ∷ w) = refl ∷ pad-scale p k w

homogeneous : ∀ {p n} (h : Vec Carrier p) k (w : Vec Carrier n) → reduce h (k ⊙ w) ≋ (k ⊙ reduce h w)
homogeneous {p} h k w = ≋-sym (unique h (k ⊙ w) (k ⊙ quotient h w) (k ⊙ reduce h w)
  (≋-trans (compose-scale h k (quotient h w) (reduce h w)) (≋-trans (⊙-cong k (witness h w)) (≋-sym (pad-scale p k w)))))
