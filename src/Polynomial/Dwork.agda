{-# OPTIONS --safe --without-K #-}
-- Dwork's criterion over a commutative ring A with a Frobenius lift σ, for the base p = n+1.
--
-- Hypotheses: σ : A → A is a ring homomorphism with p ∣ σ(a) − a^p for all a (`frob`), and p is cancellable (`cancel`).
-- Ghost components w_m(x) = Σ_{i≤m} p^i x_i^(p^(m−i)). A sequence z is a sequence of ghost components of some x iff
--     p^(h+1) ∣ z_(h+1) − σ(z_h)   for all h,        (`dwork-iff`)
-- and x is then unique (`ghost-injective`).
-- Proof (as in `Arithmetic.IntegerDwork`, where A = ℤ and σ = id): w_(g+1)(x) = S_g(x) + p^(g+1) x_(g+1) with
-- S_g(x) = Σ_{i≤g} p^i x_i^(p^(g+1−i)); and p^(g+1) ∣ S_g(x) − σ(w_g(x)) because term i is
-- p^i (x_i^(p^(k+1)) − σ(x_i)^(p^k)), k = g−i, and `lift-iter` applies to σ(x_i) ≡ x_i^p (mod p).
-- Reference: M. Hazewinkel, Witt vectors. Part 1, arXiv:0804.3888, §5; J. Dwork, "On the Artin–Hasse exponential".
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; suc)
module Polynomial.Dwork {c ℓ} (A : CommutativeRing c ℓ) (n : ℕ)
  (σ : CommutativeRing.Carrier A → CommutativeRing.Carrier A)
  (σ-hom : IsRingHomomorphism (CommutativeRing.rawRing A) (CommutativeRing.rawRing A) σ)
  where

open import Data.Nat.Base as ℕ using (zero; _≤_; _∸_) renaming (_<_ to _<ₙ_; _^_ to _^ⁿ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡
open CommutativeRing A
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-homo-+)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-cong; ^-homo-*; ^-assocʳ)
open import Polynomial.IntegerSolver A using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Polynomial.GhostLift A using (N; lift-iter)
open import Polynomial.GhostSum A
private module H = IsRingHomomorphism σ-hom

p : ℕ
p = suc n

------------------------------------------------------------------------
-- σ fixes natural multiples of 1 and powers of N.

σ-nat : ∀ k → σ (k × 1#) ≈ k × 1#
σ-nat zero = H.0#-homo
σ-nat (suc k) = trans (H.+-homo 1# (k × 1#)) (+-cong H.1#-homo (σ-nat k))
  where open import Algebra.Properties.Semiring.Mult semiring using ()

σ-pow : ∀ x k → σ (x ^ k) ≈ σ x ^ k
σ-pow x zero = H.1#-homo
σ-pow x (suc k) = trans (H.*-homo x (x ^ k)) (*-cong refl (σ-pow x k))

σ-N : ∀ k → σ (N n ^ k) ≈ N n ^ k
σ-N k = trans (σ-pow (N n) k) (^-cong {σ (N n)} {N n} {k} {k} (σ-nat (suc n)) ≡.refl)

-- N^a ∣ N^b for a ≤ b.
N-mono : ∀ {a b} → a ≤ b → (N n ^ a) ∣ᴬ (N n ^ b)
N-mono {a} le with NP.m≤n⇒∃[o]m+o≡n le
... | o , ≡.refl = (N n ^ o) , trans (^-homo-* (N n) a o) refl

∣-cong-d : ∀ {d d′ x} → d ≈ d′ → d ∣ᴬ x → d′ ∣ᴬ x
∣-cong-d {d} {d′} e (q , eq) = q , trans eq (*-cong e refl)

∣-scale : ∀ {d x} c → d ∣ᴬ x → (c * d) ∣ᴬ (c * x)
∣-scale {d} c (q , e) = q , trans (*-cong refl e) (solve 3 (λ c d q → c :* (d :* q) := (c :* d) :* q) refl c d q)

∣-neg : ∀ {d x} → d ∣ᴬ x → d ∣ᴬ (- x)
∣-neg {d} (q , e) = (- q) , trans (-‿cong e) (solve 2 (λ d q → :- (d :* q) := d :* (:- q)) refl d q)

------------------------------------------------------------------------
-- Ghost components.

-- Term i of the m-th ghost component: p^i · x_i^(p^(m−i)).
term : ℕ → (ℕ → Carrier) → ℕ → Carrier
term m x i = N n ^ i * (x i ^ (p ^ⁿ (m ∸ i)))

ghost : ℕ → (ℕ → Carrier) → Carrier
ghost m x = ∑ (suc m) (term m x)

-- S_g(x) = Σ_{i≤g} p^i x_i^(p^(g+1−i)).
Sg : ℕ → (ℕ → Carrier) → Carrier
Sg g x = ∑ (suc g) (term (suc g) x)

ghost-suc : ∀ g x → ghost (suc g) x ≡.≡ Sg g x + term (suc g) x (suc g)
ghost-suc g x = ≡.refl

top-term : ∀ g x → term (suc g) x (suc g) ≈ N n ^ suc g * x (suc g)
top-term g x = *-cong refl (trans (^-cong {x (suc g)} {x (suc g)} {p ^ⁿ (suc g ∸ suc g)} {1} refl (≡.cong (p ^ⁿ_) (NP.n∸n≡0 g))) (*-identityʳ _))

ghost-zero : ∀ x → ghost 0 x ≈ x 0
ghost-zero x = solve 1 (λ a → con (+ 0) :+ con (+ 1) :* (a :* con (+ 1)) := a) refl (x 0)

module WithFrobenius (frob : ∀ a → (N n) ∣ᴬ (σ a - a ^ p)) where

  -- One term of S_g − σ(w_g).
  term-div : ∀ g x i → i ≤ g → (N n ^ suc g) ∣ᴬ (term (suc g) x i - σ (term g x i))
  term-div g x i i≤g with NP.m≤n⇒∃[o]m+o≡n i≤g
  ... | k , ≡.refl = ∣-cong (sym lhs) (∣-cong-d eqN (∣-scale (N n ^ i) (∣-neg core)))
    where
    xi = x i
    e1 : (i ℕ.+ k) ∸ i ≡.≡ k
    e1 = NP.m+n∸m≡n i k
    e2 : suc (i ℕ.+ k) ∸ i ≡.≡ suc k
    e2 = ≡.trans (≡.cong (_∸ i) (≡.sym (NP.+-suc i k))) (NP.m+n∸m≡n i (suc k))
    -- σ x_i ≡ x_i^p mod p, hence N^(k+1) ∣ σ(x_i)^(p^k) − (x_i^p)^(p^k).
    core : (N n ^ suc k) ∣ᴬ ((σ xi) ^ (p ^ⁿ k) - (xi ^ p) ^ (p ^ⁿ k))
    core = lift-iter n k (σ xi) (xi ^ p) (∣-cong-d (sym (*-identityʳ (N n))) (frob xi))
    xpow : xi ^ (p ^ⁿ suc k) ≈ (xi ^ p) ^ (p ^ⁿ k)
    xpow = trans (^-cong {xi} {xi} {p ^ⁿ suc k} {p ℕ.* p ^ⁿ k} refl ≡.refl)
      (trans (^-cong {xi} {xi} {p ℕ.* p ^ⁿ k} {p ℕ.* p ^ⁿ k} refl ≡.refl) (sym (^-assocʳ xi p (p ^ⁿ k))))
    lhs : term (suc (i ℕ.+ k)) x i - σ (term (i ℕ.+ k) x i) ≈ N n ^ i * (- ((σ xi) ^ (p ^ⁿ k) - (xi ^ p) ^ (p ^ⁿ k)))
    lhs = trans (+-cong t1 (-‿cong t2)) (solve 3 (λ Ni U V → Ni :* U :+ :- (Ni :* V) := Ni :* (:- (V :+ :- U))) refl (N n ^ i) ((xi ^ p) ^ (p ^ⁿ k)) ((σ xi) ^ (p ^ⁿ k)))
      where
      t1 : term (suc (i ℕ.+ k)) x i ≈ N n ^ i * (xi ^ p) ^ (p ^ⁿ k)
      t1 = *-cong refl (trans (^-cong {xi} {xi} {p ^ⁿ (suc (i ℕ.+ k) ∸ i)} {p ^ⁿ suc k} refl (≡.cong (p ^ⁿ_) e2)) xpow)
      t2 : σ (term (i ℕ.+ k) x i) ≈ N n ^ i * (σ xi) ^ (p ^ⁿ k)
      t2 = trans (H.*-homo (N n ^ i) _) (*-cong (σ-N i) (trans (σ-pow xi (p ^ⁿ (i ℕ.+ k ∸ i))) (^-cong {σ xi} {σ xi} {p ^ⁿ (i ℕ.+ k ∸ i)} {p ^ⁿ k} refl (≡.cong (p ^ⁿ_) e1))))
    eqN : N n ^ i * N n ^ suc k ≈ N n ^ suc (i ℕ.+ k)
    eqN = trans (sym (^-homo-* (N n) i (suc k))) (^-cong {N n} {N n} {i ℕ.+ suc k} {suc (i ℕ.+ k)} refl (NP.+-suc i k))

  shift-div : ∀ g x → (N n ^ suc g) ∣ᴬ (Sg g x - σ (ghost g x))
  shift-div g x = ∣-cong (sym eq1) (∣-∑ (suc g) (N n ^ suc g) _ (λ i i<sg → term-div g x i (NP.≤-pred i<sg)))
    where
    eq1 : Sg g x - σ (ghost g x) ≈ ∑ (suc g) (λ i → term (suc g) x i - σ (term g x i))
    eq1 = trans (+-cong refl (-‿cong (∑-hom σ σ-hom (suc g) (term g x)))) (∑-sub (suc g) (term (suc g) x) (λ i → σ (term g x i)))

  -- Necessity of Dwork's congruences: p^(g+1) ∣ w_(g+1)(x) − σ(w_g(x)).
  dwork-necessary : ∀ x g → (N n ^ suc g) ∣ᴬ (ghost (suc g) x - σ (ghost g x))
  dwork-necessary x g = ∣-cong eq (∣-add (shift-div g x) (∣-self (N n ^ suc g) (x (suc g))))
    where
    eq : (Sg g x - σ (ghost g x)) + N n ^ suc g * x (suc g) ≈ ghost (suc g) x - σ (ghost g x)
    eq = trans (solve 3 (λ s w t → (s :+ :- w) :+ t := (s :+ t) :+ :- w) refl (Sg g x) (σ (ghost g x)) (N n ^ suc g * x (suc g)))
           (+-cong (+-cong refl (sym (top-term g x))) refl)
