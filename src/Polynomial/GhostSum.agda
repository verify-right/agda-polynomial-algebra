{-# OPTIONS --safe --without-K #-}
-- Divisibility d ∣ x (x = d·q) and finite sums ∑_{i<k} f i in a commutative ring, with the lemmas used for ghost components:
-- divisibility is closed under sums, differences, multiples and ≈; sums are additive, scale, respect pointwise ≈ and
-- commute with a ring homomorphism.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.GhostSum {c ℓ} (A : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open CommutativeRing A
open import Polynomial.IntegerSolver A using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Polynomial.GhostLift A using (_∣ᴬ_) public

∣-cong : ∀ {d x y} → x ≈ y → d ∣ᴬ x → d ∣ᴬ y
∣-cong e (q , eq) = q , trans (sym e) eq

∣-zero : ∀ d → d ∣ᴬ 0#
∣-zero d = 0# , sym (zeroʳ d)

∣-add : ∀ {d x y} → d ∣ᴬ x → d ∣ᴬ y → d ∣ᴬ (x + y)
∣-add {d} (a , ea) (b , eb) = (a + b) , trans (+-cong ea eb) (sym (distribˡ d a b))

∣-sub : ∀ {d x y} → d ∣ᴬ x → d ∣ᴬ y → d ∣ᴬ (x - y)
∣-sub {d} {x} {y} (a , ea) (b , eb) = (a - b) , trans (+-cong ea (-‿cong eb)) (solve 3 (λ d a b → d :* a :+ :- (d :* b) := d :* (a :+ :- b)) refl d a b)

∣-mulʳ : ∀ {d x} c → d ∣ᴬ x → d ∣ᴬ (c * x)
∣-mulʳ {d} {x} c (a , ea) = (c * a) , trans (*-cong refl ea) (solve 3 (λ c d a → c :* (d :* a) := d :* (c :* a)) refl c d a)

∣-mulˡ : ∀ {d x} c → d ∣ᴬ x → d ∣ᴬ (x * c)
∣-mulˡ {d} {x} c h = ∣-cong (*-comm c x) (∣-mulʳ c h)

∣-trans : ∀ {d e x} → d ∣ᴬ e → e ∣ᴬ x → d ∣ᴬ x
∣-trans {d} (a , ea) (b , eb) = (a * b) , trans eb (trans (*-cong ea refl) (*-assoc d a b))

-- d ∣ d·x.
∣-self : ∀ d x → d ∣ᴬ (d * x)
∣-self d x = x , refl

-- ∑_{i<k} f i.
open import Polynomial.BoundedSum A public using ()
  renaming (sumN to ∑; sumN-cong to ∑-cong; sumN-+ to ∑-add; sumN-scale to ∑-scale)
open import Polynomial.BoundedSum A using (sumN-rules)
open import Algebra.BoundedSum using (hom; module Laws)
open import Polynomial.Elimination +-monoid using (homomorphism)

∑-neg : ∀ k f → ∑ k (λ i → - f i) ≈ - ∑ k f
∑-neg k f = sym (hom +-monoid +-monoid sumN-rules sumN-rules (homomorphism -‿cong
  (λ x y → solve 2 (λ a b → :- (a :+ b) := :- a :+ :- b) refl x y) (solve 0 (:- con (+ 0) := con (+ 0)) refl)) k f)

∑-sub : ∀ k f g → ∑ k f - ∑ k g ≈ ∑ k (λ i → f i - g i)
∑-sub k f g = trans (+-cong refl (sym (∑-neg k g))) (sym (∑-add k f (λ i → - g i)))

∣-∑ : ∀ k d f → (∀ i → i ℕ.< k → d ∣ᴬ f i) → d ∣ᴬ ∑ k f
∣-∑ k d f = Laws.closed +-monoid sumN-rules (d ∣ᴬ_) (λ e → ∣-cong (sym e)) (∣-zero d) ∣-add k

-- A ring homomorphism σ : A → A commutes with ∑.
module _ (σ : Carrier → Carrier) (σ-hom : IsRingHomomorphism rawRing rawRing σ) where
  private module H = IsRingHomomorphism σ-hom
  ∑-hom : ∀ k f → σ (∑ k f) ≈ ∑ k (λ i → σ (f i))
  ∑-hom = hom +-monoid +-monoid sumN-rules sumN-rules H.+-isMonoidHomomorphism

-- a ≈ b + d·w  ⇒  d ∣ a − b.
∣-from-cong : ∀ {d a b} w → a ≈ b + d * w → d ∣ᴬ (a - b)
∣-from-cong {d} {a} {b} w e = w , trans (+-cong e refl)
  (solve 3 (λ b p w → (b :+ p :* w) :+ :- b := p :* w) refl b d w)
