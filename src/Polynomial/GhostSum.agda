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
∑ : ℕ → (ℕ → Carrier) → Carrier
∑ zero f = 0#
∑ (suc k) f = ∑ k f + f k

∑-cong : ∀ k {f g} → (∀ i → i ℕ.< k → f i ≈ g i) → ∑ k f ≈ ∑ k g
∑-cong zero h = refl
∑-cong (suc k) h = +-cong (∑-cong k (λ i i<k → h i (ℕ.s≤s (Data.Nat.Properties.<⇒≤ i<k)))) (h k (Data.Nat.Properties.n<1+n k))
  where import Data.Nat.Properties

∑-add : ∀ k f g → ∑ k (λ i → f i + g i) ≈ ∑ k f + ∑ k g
∑-add zero f g = sym (+-identityˡ 0#)
∑-add (suc k) f g = trans (+-cong (∑-add k f g) refl) (solve 4 (λ a b u v → (a :+ b) :+ (u :+ v) := (a :+ u) :+ (b :+ v)) refl (∑ k f) (∑ k g) (f k) (g k))

∑-neg : ∀ k f → ∑ k (λ i → - f i) ≈ - ∑ k f
∑-neg zero f = solve 0 (con (+ 0) := :- con (+ 0)) refl
∑-neg (suc k) f = trans (+-cong (∑-neg k f) refl) (solve 2 (λ a b → :- a :+ :- b := :- (a :+ b)) refl (∑ k f) (f k))

∑-sub : ∀ k f g → ∑ k f - ∑ k g ≈ ∑ k (λ i → f i - g i)
∑-sub k f g = trans (+-cong refl (sym (∑-neg k g))) (sym (∑-add k f (λ i → - g i)))

∑-scale : ∀ k c f → c * ∑ k f ≈ ∑ k (λ i → c * f i)
∑-scale zero c f = zeroʳ c
∑-scale (suc k) c f = trans (distribˡ c (∑ k f) (f k)) (+-cong (∑-scale k c f) refl)

∣-∑ : ∀ k d f → (∀ i → i ℕ.< k → d ∣ᴬ f i) → d ∣ᴬ ∑ k f
∣-∑ zero d f h = ∣-zero d
∣-∑ (suc k) d f h = ∣-add (∣-∑ k d f (λ i i<k → h i (ℕ.s≤s (Data.Nat.Properties.<⇒≤ i<k)))) (h k (Data.Nat.Properties.n<1+n k))
  where import Data.Nat.Properties

-- A ring homomorphism σ : A → A commutes with ∑.
module _ (σ : Carrier → Carrier) (σ-hom : IsRingHomomorphism rawRing rawRing σ) where
  private module H = IsRingHomomorphism σ-hom
  ∑-hom : ∀ k f → σ (∑ k f) ≈ ∑ k (λ i → σ (f i))
  ∑-hom zero f = H.0#-homo
  ∑-hom (suc k) f = trans (H.+-homo (∑ k f) (f k)) (+-cong (∑-hom k f) refl)

-- a ≈ b + d·w  ⇒  d ∣ a − b.
∣-from-cong : ∀ {d a b} w → a ≈ b + d * w → d ∣ᴬ (a - b)
∣-from-cong {d} {a} {b} w e = w , trans (+-cong e refl)
  (solve 3 (λ b p w → (b :+ p :* w) :+ :- b := p :* w) refl b d w)
