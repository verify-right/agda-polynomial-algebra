{-# OPTIONS --safe --cubical-compatible #-}
-- Evaluation semantics for the constructive monic-division operations.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.MonicEvaluation {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; _++_)
open import Polynomial.Vector semiring using (eval; eval-cong; eval-append)
open import Polynomial.Monic R using (restore; compose; zeros; quotient; remainder; reconstruct)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:+_; _:*_; _:=_)
open import Relation.Binary.Reasoning.Setoid setoid
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Polynomial.Hasse commutativeSemiring using (eval-zeros)

-- Restore adds h times the monic divisor to the remainder.
restore-eval : ∀ {p} (g : Vec Carrier p) h (r : Vec Carrier p) x →
  eval (restore g h r) x ≈ eval r x + h * eval (g ++ (1# ∷ [])) x
restore-eval [] h [] x = begin
  h + x * 0# ≈⟨ +-cong refl (zeroʳ x) ⟩
  h + 0# ≈⟨ +-identityʳ h ⟩
  h ≈⟨ sym (*-identityʳ h) ⟩
  h * 1# ≈⟨ *-cong refl (sym (trans (+-cong refl (zeroʳ x)) (+-identityʳ 1#))) ⟩
  h * (1# + x * 0#) ≈⟨ sym (+-identityˡ _) ⟩
  0# + h * (1# + x * 0#) ∎
restore-eval (a ∷ g) h (b ∷ r) x = begin
  (b + h * a) + x * eval (restore g h r) x
    ≈⟨ +-cong refl (*-cong refl (restore-eval g h r x)) ⟩
  (b + h * a) + x * (eval r x + h * eval (g ++ (1# ∷ [])) x)
    ≈⟨ solve 6 (λ b h a x r f → (b :+ h :* a) :+ x :* (r :+ h :* f) := (b :+ x :* r) :+ h :* (a :+ x :* f)) refl b h a x (eval r x) (eval (g ++ (1# ∷ [])) x) ⟩
  (b + x * eval r x) + h * (a + x * eval (g ++ (1# ∷ [])) x) ∎

private
  eval-head-tail : ∀ {p} (v : Vec Carrier (suc p)) x →
    eval v x ≈ Data.Vec.Base.head v + x * eval (Data.Vec.Base.tail v) x
  eval-head-tail (a ∷ as) x = refl

-- The composed coefficient vector denotes q·(g+X^p)+r.
compose-eval : ∀ {p n} (g : Vec Carrier p) (q : Vec Carrier n) (r : Vec Carrier p) x →
  eval (compose g q r) x ≈ eval q x * eval (g ++ (1# ∷ [])) x + eval r x
compose-eval g [] r x = sym (trans (+-cong (zeroˡ _) refl) (+-identityˡ (eval r x)))
compose-eval g (h ∷ q) r x = begin
  Data.Vec.Base.head restored + x * eval (compose g q (Data.Vec.Base.tail restored)) x
    ≈⟨ +-cong refl (*-cong refl (compose-eval g q (Data.Vec.Base.tail restored) x)) ⟩
  Data.Vec.Base.head restored + x * (eval q x * f + eval (Data.Vec.Base.tail restored) x)
    ≈⟨ solve 5 (λ a x q f b → a :+ x :* (q :* f :+ b) := (a :+ x :* b) :+ (x :* q) :* f) refl (Data.Vec.Base.head restored) x (eval q x) f (eval (Data.Vec.Base.tail restored) x) ⟩
  (Data.Vec.Base.head restored + x * eval (Data.Vec.Base.tail restored) x) + (x * eval q x) * f
    ≈⟨ +-cong (sym (eval-head-tail restored x)) refl ⟩
  eval restored x + (x * eval q x) * f
    ≈⟨ +-cong (restore-eval g h r x) refl ⟩
  (eval r x + h * f) + (x * eval q x) * f
    ≈⟨ solve 5 (λ r h f x q → (r :+ h :* f) :+ (x :* q) :* f := (h :+ x :* q) :* f :+ r) refl (eval r x) h f x (eval q x) ⟩
  (h + x * eval q x) * f + eval r x ∎
  where
  restored = restore g h r
  f = eval (g ++ (1# ∷ [])) x

-- Reconstruction gives the usual quotient-and-remainder identity at every
-- point, independently of any field or no-zero-divisors assumption.
division-eval : ∀ {p n} (g : Vec Carrier p) (w : Vec Carrier n) x →
  eval w x ≈ eval (quotient g w) x * eval (g ++ (1# ∷ [])) x + eval (remainder g w) x
division-eval {p} g w x = trans (sym padded)
  (trans (sym (eval-cong (compose g (quotient g w) (remainder g w)) (w ++ zeros p)
    (PW.lookup (reconstruct g w)) x)) (compose-eval g (quotient g w) (remainder g w) x))
  where
  padded = trans (eval-append w (zeros p) x)
    (trans (+-cong refl (trans (*-cong refl (eval-zeros p x)) (zeroʳ _))) (+-identityʳ (eval w x)))
