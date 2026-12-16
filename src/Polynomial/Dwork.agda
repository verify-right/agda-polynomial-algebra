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
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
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

  ------------------------------------------------------------------------
  -- Ghost components depend only on the coordinates they involve.

  ghost-ext : ∀ m x y → (∀ i → i ≤ m → x i ≈ y i) → ghost m x ≈ ghost m y
  ghost-ext m x y h = ∑-cong (suc m) (λ i i<sm → *-cong refl (^-cong {x i} {y i} {p ^ⁿ (m ∸ i)} {p ^ⁿ (m ∸ i)} (h i (NP.≤-pred i<sm)) ≡.refl))

  S-ext : ∀ g x y → (∀ i → i ≤ g → x i ≈ y i) → Sg g x ≈ Sg g y
  S-ext g x y h = ∑-cong (suc g) (λ i i<sg → *-cong refl (^-cong {x i} {y i} {p ^ⁿ (suc g ∸ i)} {p ^ⁿ (suc g ∸ i)} (h i (NP.≤-pred i<sg)) ≡.refl))

  -- Updating one coordinate.
  upd : (ℕ → Carrier) → ℕ → Carrier → ℕ → Carrier
  upd x k v i with i NP.≟ k
  ... | yes _ = v
  ... | no _ = x i

  upd-hit : ∀ x k v → upd x k v k ≡.≡ v
  upd-hit x k v with k NP.≟ k
  ... | yes _ = ≡.refl
  ... | no ne = ⊥-elim (ne ≡.refl)

  upd-miss : ∀ x k v i → i <ₙ k → upd x k v i ≡.≡ x i
  upd-miss x k v i i<k with i NP.≟ k
  ... | yes e = ⊥-elim (NP.<⇒≢ i<k e)
  ... | no _ = ≡.refl

  lift≡ : ∀ {a b} → a ≡.≡ b → a ≈ b
  lift≡ ≡.refl = refl

  ghost-upd-low : ∀ h x v m → m ≤ h → ghost m (upd x (suc h) v) ≈ ghost m x
  ghost-upd-low h x v m m≤h = ghost-ext m (upd x (suc h) v) x (λ i i≤m → lift≡ (upd-miss x (suc h) v i (ℕ.s≤s (NP.≤-trans i≤m m≤h))))

  ghost-upd-top : ∀ h x v → ghost (suc h) (upd x (suc h) v) ≈ Sg h x + N n ^ suc h * v
  ghost-upd-top h x v = trans (+-cong (S-ext h (upd x (suc h) v) x (λ i i≤h → lift≡ (upd-miss x (suc h) v i (ℕ.s≤s i≤h)))) (top-term h (upd x (suc h) v)))
    (+-cong refl (*-cong refl (lift≡ (upd-hit x (suc h) v))))

  -- Dwork's congruences for z.
  Dwork : (ℕ → Carrier) → Set _
  Dwork z = ∀ h → (N n ^ suc h) ∣ᴬ (z (suc h) - σ (z h))

  next-inv : ∀ (z : ℕ → Carrier) h x v → (∀ m → m ≤ h → ghost m x ≈ z m) → z (suc h) - Sg h x ≈ N n ^ suc h * v →
    ∀ m → m ≤ suc h → ghost m (upd x (suc h) v) ≈ z m
  next-inv z h x v inv eq m m≤ = go (NP.m≤n⇒m<n∨m≡n m≤)
    where
    go : m <ₙ suc h ⊎ m ≡.≡ suc h → ghost m (upd x (suc h) v) ≈ z m
    go (inj₁ m<sh) = trans (ghost-upd-low h x v m (NP.≤-pred m<sh)) (inv m (NP.≤-pred m<sh))
    go (inj₂ ≡.refl) = trans (ghost-upd-top h x v) (trans (+-cong refl (sym eq))
      (solve 2 (λ s zz → s :+ (zz :+ :- s) := zz) refl (Sg h x) (z (suc h))))

  ------------------------------------------------------------------------
  -- Sufficiency: construction of the coordinates by exact division.

  module Construct (z : ℕ → Carrier) (dz : Dwork z) where

    Inv : ℕ → (ℕ → Carrier) → Set _
    Inv h x = ∀ m → m ≤ h → ghost m x ≈ z m

    -- z_(h+1) − S_h(x) is divisible by p^(h+1) when w_h(x) = z_h.
    exact : ∀ h x → Inv h x → (N n ^ suc h) ∣ᴬ (z (suc h) - Sg h x)
    exact h x inv = ∣-cong (sym eq) (∣-add (∣-sub (dz h) (shift-div h x)) (∣-cong (sym uw) (∣-zero (N n ^ suc h))))
      where
      u = σ (z h)
      w = σ (ghost h x)
      uw : u - w ≈ 0#
      uw = trans (+-cong (H.⟦⟧-cong (sym (inv h NP.≤-refl))) refl) (solve 1 (λ a → a :+ :- a := con (+ 0)) refl w)
      eq : z (suc h) - Sg h x ≈ ((z (suc h) - u) - (Sg h x - w)) + (u - w)
      eq = solve 4 (λ z′ s u w → z′ :+ :- s := ((z′ :+ :- u) :+ :- (s :+ :- w)) :+ (u :+ :- w)) refl (z (suc h)) (Sg h x) u w

    quot : ∀ h x → Inv h x → Σ Carrier (λ v → z (suc h) - Sg h x ≈ N n ^ suc h * v)
    quot h x inv = exact h x inv

    Stage : ℕ → Set _
    Stage h = Σ (ℕ → Carrier) (Inv h)

    base : Stage 0
    base = (λ _ → z 0) , λ m m≤0 → ≡.subst (λ t → ghost t (λ _ → z 0) ≈ z t) (≡.sym (NP.n≤0⇒n≡0 m≤0)) (ghost-zero (λ _ → z 0))

    next : ∀ h → Stage h → Stage (suc h)
    next h s = upd (proj₁ s) (suc h) (proj₁ (quot h (proj₁ s) (proj₂ s))) ,
               next-inv z h (proj₁ s) (proj₁ (quot h (proj₁ s) (proj₂ s))) (proj₂ s) (proj₂ (quot h (proj₁ s) (proj₂ s)))

    build : ∀ h → Stage h
    build zero = base
    build (suc h) = next h (build h)

    stable : ∀ m i → i ≤ m → proj₁ (build m) i ≡.≡ proj₁ (build i) i
    stable zero i i≤0 = ≡.subst (λ t → proj₁ base t ≡.≡ proj₁ (build t) t) (≡.sym (NP.n≤0⇒n≡0 i≤0)) ≡.refl
    stable (suc m) i i≤ with NP.m≤n⇒m<n∨m≡n i≤
    ... | inj₁ i<sm = ≡.trans (upd-miss (proj₁ (build m)) (suc m) _ i i<sm) (stable m i (NP.≤-pred i<sm))
    ... | inj₂ ≡.refl = ≡.refl

    coordinate : ℕ → Carrier
    coordinate i = proj₁ (build i) i

    -- Dwork sufficiency: the constructed coordinates have ghost components z.
    dwork-construct : ∀ m → ghost m coordinate ≈ z m
    dwork-construct m = trans (ghost-ext m coordinate (proj₁ (build m)) (λ i i≤m → lift≡ (≡.sym (stable m i i≤m)))) (proj₂ (build m) m NP.≤-refl)

  ------------------------------------------------------------------------
  -- Uniqueness (needs cancellation of p) and the criterion.

  module Unique (cancel : ∀ x y → N n * x ≈ N n * y → x ≈ y) where

    assocN : ∀ k x → N n ^ suc k * x ≈ N n * (N n ^ k * x)
    assocN k x = *-assoc (N n) (N n ^ k) x

    cancel-pow : ∀ k x y → N n ^ k * x ≈ N n ^ k * y → x ≈ y
    cancel-pow zero x y e = trans (sym (*-identityˡ x)) (trans e (*-identityˡ y))
    cancel-pow (suc k) x y e = cancel-pow k x y (cancel _ _ (trans (sym (assocN k x)) (trans e (assocN k y))))

    -- Ghost components determine the coordinates.
    m≤n⇒m≤1+n′ : ∀ {a b} → suc a ≤ b → a ≤ b
    m≤n⇒m≤1+n′ le = NP.≤-trans (NP.n≤1+n _) le

    -- Bounded form: w_m for m ≤ M determine the coordinates i ≤ M.
    ghost-injective-upto : ∀ M x y → (∀ m → m ≤ M → ghost m x ≈ ghost m y) → ∀ i → i ≤ M → x i ≈ y i
    ghost-injective-upto M x y h i i≤M = go M NP.≤-refl i i≤M
      where
      go : ∀ m → m ≤ M → ∀ i → i ≤ m → x i ≈ y i
      go zero m≤M i i≤0 = ≡.subst (λ t → x t ≈ y t) (≡.sym (NP.n≤0⇒n≡0 i≤0))
        (trans (sym (ghost-zero x)) (trans (h 0 m≤M) (ghost-zero y)))
      go (suc m) sm≤M i i≤ with NP.m≤n⇒m<n∨m≡n i≤
      ... | inj₁ i<sm = go m (m≤n⇒m≤1+n′ sm≤M) i (NP.≤-pred i<sm)
      ... | inj₂ ≡.refl = cancel-pow (suc m) _ _ (+-cancelˡ-≈ (Sg m y) top)
        where
        Sxy : Sg m x ≈ Sg m y
        Sxy = S-ext m x y (λ j j≤m → go m (m≤n⇒m≤1+n′ sm≤M) j j≤m)
        gx : ghost (suc m) x ≈ Sg m x + N n ^ suc m * x (suc m)
        gx = +-cong refl (top-term m x)
        gy : ghost (suc m) y ≈ Sg m y + N n ^ suc m * y (suc m)
        gy = +-cong refl (top-term m y)
        top : Sg m y + N n ^ suc m * x (suc m) ≈ Sg m y + N n ^ suc m * y (suc m)
        top = trans (+-cong (sym Sxy) refl) (trans (sym gx) (trans (h (suc m) sm≤M) gy))
        +-cancelˡ-≈ : ∀ a {b c} → a + b ≈ a + c → b ≈ c
        +-cancelˡ-≈ a {b} {c} e = trans (sym (r a b)) (trans (+-cong e refl) (r a c))
          where r : ∀ a b → (a + b) - a ≈ b
                r a b = solve 2 (λ a b → (a :+ b) :+ :- a := b) refl a b

    ghost-injective : ∀ x y → (∀ m → ghost m x ≈ ghost m y) → ∀ i → x i ≈ y i
    ghost-injective x y h i = ghost-injective-upto i x y (λ m _ → h m) i NP.≤-refl

  -- The criterion: z is the sequence of ghost components of some coordinates iff Dwork z.
  dwork-necessary′ : ∀ z → (Σ (ℕ → Carrier) (λ x → ∀ m → ghost m x ≈ z m)) → Dwork z
  dwork-necessary′ z (x , hx) g = ∣-cong
    (+-cong (hx (suc g)) (-‿cong (H.⟦⟧-cong (hx g)))) (dwork-necessary x g)

  dwork-complete : ∀ z → Dwork z → Σ (ℕ → Carrier) (λ x → ∀ m → ghost m x ≈ z m)
  dwork-complete z dz = Construct.coordinate z dz , Construct.dwork-construct z dz

  ------------------------------------------------------------------------
  -- Dwork sequences are closed under sums and products.

  Dwork-ghost : ∀ x → Dwork (λ m → ghost m x)
  Dwork-ghost = dwork-necessary

  Dwork-+ : ∀ {z w} → Dwork z → Dwork w → Dwork (λ m → z m + w m)
  Dwork-+ {z} {w} dz dw h = ∣-cong eq (∣-add (dz h) (dw h))
    where
    eq : (z (suc h) - σ (z h)) + (w (suc h) - σ (w h)) ≈ (z (suc h) + w (suc h)) - σ (z h + w h)
    eq = trans (solve 4 (λ a b c d → (a :+ :- b) :+ (c :+ :- d) := (a :+ c) :+ :- (b :+ d)) refl (z (suc h)) (σ (z h)) (w (suc h)) (σ (w h)))
           (+-cong refl (-‿cong (sym (H.+-homo (z h) (w h)))))

  Dwork-neg : ∀ {z} → Dwork z → Dwork (λ m → - z m)
  Dwork-neg {z} dz h = ∣-cong eq (∣-neg (dz h))
    where
    eq : - (z (suc h) - σ (z h)) ≈ - z (suc h) - σ (- z h)
    eq = trans (solve 2 (λ a b → :- (a :+ :- b) := :- a :+ b) refl (z (suc h)) (σ (z h)))
           (+-cong refl (sym (trans (-‿cong (H.-‿homo (z h))) (solve 1 (λ c → :- (:- c) := c) refl (σ (z h))))))

  Dwork-* : ∀ {z w} → Dwork z → Dwork w → Dwork (λ m → z m * w m)
  Dwork-* {z} {w} dz dw h = ∣-cong eq (∣-add (∣-mulʳ (z (suc h)) (dw h)) (∣-mulˡ (σ (w h)) (dz h)))
    where
    eq : z (suc h) * (w (suc h) - σ (w h)) + (z (suc h) - σ (z h)) * σ (w h) ≈ z (suc h) * w (suc h) - σ (z h * w h)
    eq = trans (solve 4 (λ a b c d → a :* (c :+ :- d) :+ (a :+ :- b) :* d := a :* c :+ :- (b :* d)) refl (z (suc h)) (σ (z h)) (w (suc h)) (σ (w h)))
           (+-cong refl (-‿cong (sym (H.*-homo (z h) (w h)))))

------------------------------------------------------------------------
-- Ring endomorphisms commute with ghost components.

module Endomorphism (τ : Carrier → Carrier) (τ-hom : IsRingHomomorphism rawRing rawRing τ) where
  private module T = IsRingHomomorphism τ-hom

  τ-nat : ∀ k → τ (k × 1#) ≈ k × 1#
  τ-nat zero = T.0#-homo
  τ-nat (suc k) = trans (T.+-homo 1# (k × 1#)) (+-cong T.1#-homo (τ-nat k))

  τ-pow : ∀ x k → τ (x ^ k) ≈ τ x ^ k
  τ-pow x zero = T.1#-homo
  τ-pow x (suc k) = trans (T.*-homo x (x ^ k)) (*-cong refl (τ-pow x k))

  τ-N : ∀ k → τ (N n ^ k) ≈ N n ^ k
  τ-N k = trans (τ-pow (N n) k) (^-cong {τ (N n)} {N n} {k} {k} (τ-nat (suc n)) ≡.refl)

  -- τ ∘ w_m = w_m ∘ τ.
  ghost-τ : ∀ m x → τ (ghost m x) ≈ ghost m (λ i → τ (x i))
  ghost-τ m x = trans (∑-hom τ τ-hom (suc m) (term m x))
    (∑-cong (suc m) (λ i _ → trans (T.*-homo (N n ^ i) _) (*-cong (τ-N i) (τ-pow (x i) (p ^ⁿ (m ∸ i))))))
