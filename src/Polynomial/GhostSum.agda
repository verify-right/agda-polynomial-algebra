{-# OPTIONS --safe --without-K #-}
-- Divisibility d ∣ x (x = d·q) and finite sums Σ_{i<k} f i in a commutative ring, with the lemmas used for ghost components:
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

-- Σ_{i<k} f i.
Σ : ℕ → (ℕ → Carrier) → Carrier
Σ zero f = 0#
Σ (suc k) f = Σ k f + f k

Σ-cong : ∀ k {f g} → (∀ i → i ℕ.< k → f i ≈ g i) → Σ k f ≈ Σ k g
Σ-cong zero h = refl
Σ-cong (suc k) h = +-cong (Σ-cong k (λ i i<k → h i (ℕ.s≤s (Data.Nat.Properties.<⇒≤ i<k)))) (h k (Data.Nat.Properties.n<1+n k))
  where import Data.Nat.Properties

Σ-add : ∀ k f g → Σ k (λ i → f i + g i) ≈ Σ k f + Σ k g
Σ-add zero f g = sym (+-identityˡ 0#)
Σ-add (suc k) f g = trans (+-cong (Σ-add k f g) refl) (solve 4 (λ a b u v → (a :+ b) :+ (u :+ v) := (a :+ u) :+ (b :+ v)) refl (Σ k f) (Σ k g) (f k) (g k))

Σ-neg : ∀ k f → Σ k (λ i → - f i) ≈ - Σ k f
Σ-neg zero f = solve 0 (con (+ 0) := :- con (+ 0)) refl
Σ-neg (suc k) f = trans (+-cong (Σ-neg k f) refl) (solve 2 (λ a b → :- a :+ :- b := :- (a :+ b)) refl (Σ k f) (f k))

Σ-sub : ∀ k f g → Σ k f - Σ k g ≈ Σ k (λ i → f i - g i)
Σ-sub k f g = trans (+-cong refl (sym (Σ-neg k g))) (sym (Σ-add k f (λ i → - g i)))

Σ-scale : ∀ k c f → c * Σ k f ≈ Σ k (λ i → c * f i)
Σ-scale zero c f = zeroʳ c
Σ-scale (suc k) c f = trans (distribˡ c (Σ k f) (f k)) (+-cong (Σ-scale k c f) refl)

∣-Σ : ∀ k d f → (∀ i → i ℕ.< k → d ∣ᴬ f i) → d ∣ᴬ Σ k f
∣-Σ zero d f h = ∣-zero d
∣-Σ (suc k) d f h = ∣-add (∣-Σ k d f (λ i i<k → h i (ℕ.s≤s (Data.Nat.Properties.<⇒≤ i<k)))) (h k (Data.Nat.Properties.n<1+n k))
  where import Data.Nat.Properties

-- A ring homomorphism σ : A → A commutes with Σ.
module _ (σ : Carrier → Carrier) (σ-hom : IsRingHomomorphism rawRing rawRing σ) where
  private module H = IsRingHomomorphism σ-hom
  Σ-hom : ∀ k f → σ (Σ k f) ≈ Σ k (λ i → σ (f i))
  Σ-hom zero f = H.0#-homo
  Σ-hom (suc k) f = trans (H.+-homo (Σ k f) (f k)) (+-cong (Σ-hom k f) refl)
