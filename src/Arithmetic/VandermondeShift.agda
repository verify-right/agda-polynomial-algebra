{-# OPTIONS --safe --without-K #-}
-- The Vandermonde shift identity.
--
-- For nodes b₁,…,b_a of a commutative ring, with V(b) = Π_{i<j}(b_i − b_j) and b − e_k the node vector with b_k replaced by b_k − 1,
--     (Σ_i b_i − a(a−1)/2) · V(b)  =  Σ_k b_k · V(b − e_k)                            (`shift-identity`, `shift-identity-desc`)
-- No inverses, no distinctness hypothesis, any commutative ring.  This is the algebraic input of the Aitken–Frobenius count of
-- standard Young tableaux (`Arithmetic.AitkenRecursion`).
--
-- Proof (Lagrange interpolation without division).  Put Q(y) = Π_j (y − b_j) and Q₁(y) = Q(y − 1) = Π_j (y − 1 − b_j).
--   1. V(b − e_k) = ± V(b∖k) · Π_{j≠k}(b_k − 1 − b_j) = ∓ V(b∖k) · Q₁(b_k) (`V-replace`), the sign being the one of
--      `Arithmetic.DividedDifference.sgn`.  Hence Σ_k b_k V(b − e_k) = − E_b(y·Q₁(y)) with E = `DividedDifference.E`.
--   2. y·Q₁ has degree a + 1, but E_b only sees the values at the nodes, where Q vanishes.  So y·Q₁ may be replaced by
--      H(y) = y·(Q₁(y) − Q(y)) + a·Q(y), of degree ≤ a − 1.
--   3. Writing Q = y^a − e₁ y^{a−1} + e₂ y^{a−2} + (lower) and the same for the shifted nodes b + 1 (`Q-T3`, `e₁-shift`, `e₂-shift`),
--      the coefficient of y^{a−1} in H is a(a−1)/2 − e₁ (`H-lead`).
--   4. `DividedDifference.cleared-divided-difference` gives E_b(H) = V_DD(b)·(a(a−1)/2 − e₁).
-- Reference for the classical argument: Lagrange interpolation in the form of the sum Σ_k R(b_k)/Q′(b_k) = [y^{a−1}] R for
-- deg R ≤ a − 1; Lang, Algebra, rev. 3rd ed., Ch. IV §1.  The identity itself is the key step in the Aitken–Frobenius formula for the
-- number of standard Young tableaux (A. C. Aitken 1943; G. Frobenius 1900).

open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.VandermondeShift {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Integer.Base using (+_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; map; zipWith; lookup; removeAt; replicate; _[_]≔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum)
open import Polynomial.IntegerSolver R using (solve; _:+_; _:*_; _:=_; :-_; con)
open import Arithmetic.DividedDifference R

------------------------------------------------------------------------
-- Scalars and symmetric functions

nat : ℕ → Carrier
nat ℕ.zero = 0#
nat (suc n) = 1# + nat n

-- a(a−1)/2.
tri : ℕ → Carrier
tri ℕ.zero = 0#
tri (suc n) = tri n + nat n

ypow : Carrier → ℕ → Carrier
ypow y ℕ.zero = 1#
ypow y (suc k) = y * ypow y k

-- e₁ and e₂ of a node vector.
e₁ : ∀ {n} → Vec Carrier n → Carrier
e₁ [] = 0#
e₁ (x ∷ u) = x + e₁ u

e₂ : ∀ {n} → Vec Carrier n → Carrier
e₂ [] = 0#
e₂ (x ∷ u) = e₂ u + x * e₁ u

-- Q b y = Π_j (y − b_j).
Q : ∀ {n} → Vec Carrier n → Carrier → Carrier
Q b y = prodV (map (λ m → y - m) b)

-- The nodes b_j + 1.
shiftV : ∀ {n} → Vec Carrier n → Vec Carrier n
shiftV = map (λ m → 1# + m)

e₁-shift : ∀ {n} (u : Vec Carrier n) → e₁ (shiftV u) ≈ e₁ u + nat n
e₁-shift [] = sym (+-identityˡ 0#)
e₁-shift {suc n} (x ∷ u) = trans (+-cong refl (e₁-shift u))
  (solve 5 (λ o x s k _ → (o :+ x) :+ (s :+ k) := (x :+ s) :+ (o :+ k)) refl 1# x (e₁ u) (nat n) 0#)

-- e₂(b + 1) + e₁(b) = e₂(b) + a·e₁(b) + a(a−1)/2.
e₂-shift : ∀ {n} (u : Vec Carrier n) → e₂ (shiftV u) + e₁ u ≈ e₂ u + nat n * e₁ u + tri n
e₂-shift [] = trans (+-identityˡ 0#) (sym (trans (+-identityʳ _) (trans (+-cong refl (zeroˡ 0#)) (+-identityʳ 0#))))
e₂-shift {suc n} (x ∷ w) = begin
  e₂ (shiftV w) + (1# + x) * e₁ (shiftV w) + (x + e₁ w)
    ≈⟨ +-cong (+-cong refl (*-cong refl (e₁-shift w))) refl ⟩
  e₂ (shiftV w) + (1# + x) * (e₁ w + nat n) + (x + e₁ w)
    ≈⟨ solve 6 (λ o x e2s e1 N _ → e2s :+ (o :+ x) :* (e1 :+ N) :+ (x :+ e1) := (e2s :+ e1) :+ ((o :+ x) :* (e1 :+ N) :+ x)) refl 1# x (e₂ (shiftV w)) (e₁ w) (nat n) 0# ⟩
  (e₂ (shiftV w) + e₁ w) + ((1# + x) * (e₁ w + nat n) + x)
    ≈⟨ +-cong (e₂-shift w) refl ⟩
  (e₂ w + nat n * e₁ w + tri n) + ((1# + x) * (e₁ w + nat n) + x)
    ≈⟨ solve 7 (λ _ x e2 e1 N T _ → let o = con (+ 1) in (e2 :+ N :* e1 :+ T) :+ ((o :+ x) :* (e1 :+ N) :+ x) := (e2 :+ x :* e1) :+ (o :+ N) :* (x :+ e1) :+ (T :+ N)) refl 1# x (e₂ w) (e₁ w) (nat n) (tri n) 0# ⟩
  (e₂ w + x * e₁ w) + (1# + nat n) * (x + e₁ w) + (tri n + nat n) ∎

Q-shift : ∀ {n} (u : Vec Carrier n) y → Q (shiftV u) y ≈ prodV (map (λ m → (y - 1#) - m) u)
Q-shift [] y = refl
Q-shift (x ∷ u) y = *-cong (solve 3 (λ y o x → y :+ :- (o :+ x) := (y :+ :- o) :+ :- x) refl y 1# x) (Q-shift u y)

------------------------------------------------------------------------
-- Polynomials of bounded degree, as coefficient vectors

-- D< n g: g agrees everywhere with a polynomial of degree < n.
D< : ℕ → (Carrier → Carrier) → Set (c ⊔ ℓ)
D< n g = Σ (Vec Carrier n) λ v → ∀ y → g y ≈ evalV v y

D<-cong : ∀ {n g g′} → (∀ y → g y ≈ g′ y) → D< n g → D< n g′
D<-cong e (v , p) = v , λ y → trans (sym (e y)) (p y)

D<-+ : ∀ {n g g′} → D< n g → D< n g′ → D< n (λ y → g y + g′ y)
D<-+ (v , p) (w , q) = zipWith _+_ v w , λ y → trans (+-cong (p y) (q y)) (sym (evalV-+ v w y))

D<-scale : ∀ {n g} r → D< n g → D< n (λ y → r * g y)
D<-scale r (v , p) = map (r *_) v , λ y → trans (*-cong refl (p y)) (sym (evalV-scale r v y))

D<-neg : ∀ {n g} → D< n g → D< n (λ y → - g y)
D<-neg {g = g} d = D<-cong (λ y → solve 1 (λ w → (:- con (+ 1)) :* w := :- w) refl (g y)) (D<-scale (- 1#) d)

D<-mono : ∀ {n g} → D< n g → D< (suc n) g
D<-mono (v , p) = v ∷ʳ 0# , λ y → trans (p y) (sym (evalV-snoc0 v y))

D<-y : ∀ {n g} → D< n g → D< (suc n) (λ y → y * g y)
D<-y (v , p) = 0# ∷ v , λ y → trans (*-cong refl (p y)) (sym (evalV-cons0 v y))

evalV-ypow : ∀ m y → evalV (replicate m 0# ∷ʳ 1#) y ≈ ypow y m
evalV-ypow ℕ.zero y = trans (+-cong refl (zeroʳ y)) (+-identityʳ 1#)
evalV-ypow (suc m) y = trans (evalV-cons0 (replicate m 0# ∷ʳ 1#) y) (*-cong refl (evalV-ypow m y))

D<-ypow : ∀ m → D< (suc m) (λ y → ypow y m)
D<-ypow m = replicate m 0# ∷ʳ 1# , λ y → sym (evalV-ypow m y)

evalV-snoc : ∀ {n} (v : Vec Carrier n) x y → evalV (v ∷ʳ x) y ≈ evalV v y + x * ypow y n
evalV-snoc [] x y = solve 2 (λ x y → x :+ y :* con (+ 0) := con (+ 0) :+ x :* con (+ 1)) refl x y
evalV-snoc {suc n} (z ∷ v) x y = trans (+-cong refl (*-cong refl (evalV-snoc v x y)))
  (solve 5 (λ z y e x p → z :+ y :* (e :+ x :* p) := (z :+ y :* e) :+ x :* (y :* p)) refl z y (evalV v y) x (ypow y n))

-- Lead m α f: f = α·y^m + (a polynomial of degree < m).
Lead : ℕ → Carrier → (Carrier → Carrier) → Set (c ⊔ ℓ)
Lead m α f = D< m (λ y → f y - α * ypow y m)

-- The cleared divided difference of a polynomial of degree ≤ h with top coefficient α is V(t)·α.
E-lead : ∀ h (t : Vec Carrier (suc h)) α f → Lead h α f → E t f ≈ V t * α
E-lead h t α f (v , p) = trans (E-cong t pw) (trans (cleared-divided-difference h t (v ∷ʳ α)) (*-cong refl (≡-≈ (top-snoc v α))))
  where
    pw : ∀ y → f y ≈ evalV (v ∷ʳ α) y
    pw y = trans (solve 2 (λ f q → f := (f :+ :- q) :+ q) refl (f y) (α * ypow y h))
             (trans (+-cong (p y) refl) (sym (evalV-snoc v α y)))

------------------------------------------------------------------------
-- The top three coefficients of Q

-- T3 m α β f: f = y^{m+2} + α y^{m+1} + β y^m + (a polynomial of degree < m).
T3 : ℕ → Carrier → Carrier → (Carrier → Carrier) → Set (c ⊔ ℓ)
T3 m α β f = D< m (λ y → f y - (ypow y (suc (suc m)) + (α * ypow y (suc m) + β * ypow y m)))

T3-cong : ∀ {m α α′ β β′ f} → α ≈ α′ → β ≈ β′ → T3 m α β f → T3 m α′ β′ f
T3-cong {m} α≈ β≈ = D<-cong (λ y → +-cong refl (-‿cong (+-cong refl (+-cong (*-cong α≈ refl) (*-cong β≈ refl)))))

-- Multiplying by (y − r).
T3-step : ∀ {m α β f} r → T3 m α β f → T3 (suc m) (α - r) (β - r * α) (λ y → (y - r) * f y)
T3-step {m} {α} {β} {f} r d = D<-cong (λ y → sym (pw y))
  (D<-+ (D<-y d) (D<-+ (D<-scale (- r) (D<-mono d)) (D<-scale (- (r * β)) (D<-ypow m))))
  where
    pw : ∀ y → (y - r) * f y - (ypow y (suc (suc (suc m))) + ((α - r) * ypow y (suc (suc m)) + (β - r * α) * ypow y (suc m)))
             ≈ y * (f y - (ypow y (suc (suc m)) + (α * ypow y (suc m) + β * ypow y m)))
               + ((- r) * (f y - (ypow y (suc (suc m)) + (α * ypow y (suc m) + β * ypow y m))) + (- (r * β)) * ypow y m)
    pw y = solve 6 (λ y r F α β p → (y :+ :- r) :* F :+ :- (y :* (y :* (y :* p)) :+ ((α :+ :- r) :* (y :* (y :* p)) :+ (β :+ :- (r :* α)) :* (y :* p)))
                       := y :* (F :+ :- (y :* (y :* p) :+ (α :* (y :* p) :+ β :* p))) :+ ((:- r) :* (F :+ :- (y :* (y :* p) :+ (α :* (y :* p) :+ β :* p))) :+ (:- (r :* β)) :* p))
             refl y r (f y) α β (ypow y m)

-- Q b has the leading coefficients 1, −e₁(b), e₂(b).
Q-T3 : ∀ {n} (u : Vec Carrier (suc (suc n))) → T3 n (- e₁ u) (e₂ u) (Q u)
Q-T3 {ℕ.zero} (x ∷ y ∷ []) = [] , λ z → solve 3 (λ z x y →
  (z :+ :- x) :* ((z :+ :- y) :* con (+ 1)) :+ :- (z :* (z :* con (+ 1)) :+ ((:- (x :+ (y :+ con (+ 0)))) :* (z :* con (+ 1))
    :+ ((con (+ 0) :+ y :* con (+ 0)) :+ x :* (y :+ con (+ 0))) :* con (+ 1))) := con (+ 0)) refl z x y
Q-T3 {suc n} (x ∷ w@(y ∷ r ∷ rs)) = T3-cong
  (solve 3 (λ x e _ → (:- e) :+ :- x := :- (x :+ e)) refl x (e₁ w) 0#)
  (solve 3 (λ x e2 e1 → e2 :+ :- (x :* (:- e1)) := e2 :+ x :* e1) refl x (e₂ w) (e₁ w))
  (T3-step x (Q-T3 w))

------------------------------------------------------------------------
-- The polynomial H(y) = y·(Q(y−1) − Q(y)) + a·Q(y) has degree ≤ a − 1 and top coefficient a(a−1)/2 − e₁

sub-from-add : ∀ {x y z} → x + y ≈ z → x ≈ z - y
sub-from-add {x} {y} {z} h = trans (solve 2 (λ x y → x := (x :+ y) :+ :- y) refl x y) (+-cong h refl)

-- H(y) with Q₁(y) = Q(y − 1) = Q(b + 1)(y).
Hf : ∀ {n} → Vec Carrier n → Carrier → Carrier
Hf {n} t y = y * (Q (shiftV t) y - Q t y) + nat n * Q t y

H-lead : ∀ n (t : Vec Carrier (suc (suc n))) → Lead (suc n) (tri (suc (suc n)) - e₁ t) (Hf t)
H-lead n t = D<-cong (λ y → eq y) (D<-+ K1 (D<-+ K2 (D<-+ K3 K4)))
  where
    a′ = nat (suc (suc n))
    tr = tri (suc (suc n))
    gt = Q-T3 t
    gs = T3-cong (-‿cong (e₁-shift t)) (sub-from-add (e₂-shift t)) (Q-T3 (shiftV t))
    K1 = D<-scale (a′ * e₂ t) (D<-ypow n)
    K2 = D<-y gs
    K3 = D<-y (D<-neg gt)
    K4 = D<-scale a′ (D<-mono gt)
    eq : ∀ y → _ ≈ Hf t y - (tr - e₁ t) * ypow y (suc n)
    eq y = solve 8 (λ y p Qs Qt e1 e2 a tr →
      (a :* e2) :* p :+ (y :* (Qs :+ :- (y :* (y :* p) :+ ((:- (e1 :+ a)) :* (y :* p) :+ ((e2 :+ a :* e1 :+ tr) :+ :- e1) :* p)))
        :+ (y :* (:- (Qt :+ :- (y :* (y :* p) :+ ((:- e1) :* (y :* p) :+ e2 :* p))))
        :+ a :* (Qt :+ :- (y :* (y :* p) :+ ((:- e1) :* (y :* p) :+ e2 :* p)))))
      := (y :* (Qs :+ :- Qt) :+ a :* Qt) :+ :- ((tr :+ :- e1) :* (y :* p)))
      refl y (ypow y n) (Q (shiftV t) y) (Q t y) (e₁ t) (e₂ t) a′ tr

------------------------------------------------------------------------
-- Products over a vector with one node replaced or removed

-- sg n = (−1)ⁿ.
sg : ℕ → Carrier
sg ℕ.zero = 1#
sg (suc n) = - sg n

sgn-zero : ∀ h → sgn h zero ≈ sg h
sgn-zero ℕ.zero = refl
sgn-zero (suc h) = -‿cong (sgn-zero h)

-- Π f(u_m) = (−1)ⁿ Π g(u_m) when f = −g pointwise.
flip-gen : ∀ {n} (f g : Carrier → Carrier) → (∀ m → f m ≈ - g m) → (u : Vec Carrier n) → prodV (map f u) ≈ sg n * prodV (map g u)
flip-gen f g h [] = sym (*-identityˡ 1#)
flip-gen {suc n} f g h (m ∷ w) = trans (*-cong (h m) (flip-gen f g h w))
  (solve 3 (λ g s P → (:- g) :* (s :* P) := (:- s) :* (g :* P)) refl (g m) (sg n) (prodV (map g w)))

-- Splitting off the factor at node l.
prod-removeAt : ∀ {n} (g : Carrier → Carrier) (t : Vec Carrier (suc n)) l → prodV (map g t) ≈ g (lookup t l) * prodV (map g (removeAt t l))
prod-removeAt g (x ∷ w) zero = refl
prod-removeAt g (x ∷ y ∷ w) (suc l) = trans (*-cong refl (prod-removeAt g (y ∷ w) l))
  (solve 3 (λ gx gl P → gx :* (gl :* P) := gl :* (gx :* P)) refl (g x) (g (lookup (y ∷ w) l)) (prodV (map g (removeAt (y ∷ w) l))))

prod-replace : ∀ {n} (x y : Carrier) (u : Vec Carrier (suc n)) l →
  prodV (map (_- x) (u [ l ]≔ y)) ≈ (y - x) * prodV (map (_- x) (removeAt u l))
prod-replace x y (m ∷ w) zero = refl
prod-replace x y (m ∷ w@(_ ∷ _)) (suc l) = trans (*-cong refl (prod-replace x y w l))
  (solve 3 (λ mx yx P → mx :* (yx :* P) := yx :* (mx :* P)) refl (m - x) (y - x) (prodV (map (_- x) (removeAt w l))))

-- V(t with t_l replaced by y) = (−1)^{h−l} V(t∖l) Π_{j≠l}(y − t_j).
V-replace : ∀ {h} (t : Vec Carrier (suc h)) l y →
  V (t [ l ]≔ y) ≈ sgn h l * (V (removeAt t l) * prodV (map (λ m → y - m) (removeAt t l)))
V-replace {h} (x ∷ u) zero y = trans (*-cong refl (flip-gen (_- y) (λ m → y - m) (λ m → solve 2 (λ y m → m :+ :- y := :- (y :+ :- m)) refl y m) u))
  (trans (solve 3 (λ v s P → v :* (s :* P) := s :* (v :* P)) refl (V u) (sg h) (prodV (map (λ m → y - m) u)))
    (*-cong (sym (sgn-zero h)) refl))
V-replace {suc h} (x ∷ u@(_ ∷ _)) (suc l) y = begin
  V (u [ l ]≔ y) * prodV (map (_- x) (u [ l ]≔ y))
    ≈⟨ *-cong (V-replace u l y) (prod-replace x y u l) ⟩
  (sgn h l * (V w * Pw)) * ((y - x) * Px)
    ≈⟨ solve 5 (λ s v pw yx px → (s :* (v :* pw)) :* (yx :* px) := s :* ((v :* px) :* (yx :* pw))) refl (sgn h l) (V w) Pw (y - x) Px ⟩
  sgn h l * ((V w * Px) * ((y - x) * Pw)) ∎
  where
    w = removeAt u l
    Pw = prodV (map (λ m → y - m) w)
    Px = prodV (map (_- x) w)

------------------------------------------------------------------------
-- The terms of the identity at a node

node-eq : ∀ {h} (t : Vec Carrier (suc h)) l →
  lookup t l * V (t [ l ]≔ (lookup t l - 1#)) ≈ - (sgn h l * (Hf t (lookup t l) * V (removeAt t l)))
node-eq {h} t l = begin
  y * V (t [ l ]≔ (y - 1#))
    ≈⟨ *-cong refl (V-replace t l (y - 1#)) ⟩
  y * (S * (Vr * Δ))
    ≈⟨ solve 4 (λ y s v d → y :* (s :* (v :* d)) := :- (s :* ((:- (y :* d)) :* v))) refl y S Vr Δ ⟩
  - (S * ((- (y * Δ)) * Vr))
    ≈⟨ -‿cong (*-cong refl (*-cong (sym hf) refl)) ⟩
  - (S * (Hf t y * Vr)) ∎
  where
    y = lookup t l
    S = sgn h l
    Vr = V (removeAt t l)
    Δ = prodV (map (λ m → (y - 1#) - m) (removeAt t l))
    qt : Q t y ≈ 0#
    qt = trans (prod-removeAt (λ m → y - m) t l) (trans (*-cong (-‿inverseʳ y) refl) (zeroˡ _))
    qs : Q (shiftV t) y ≈ - Δ
    qs = trans (Q-shift t y) (trans (prod-removeAt (λ m → (y - 1#) - m) t l)
           (trans (*-cong refl refl) (solve 2 (λ y d → ((y :+ :- con (+ 1)) :+ :- y) :* d := :- d) refl y Δ)))
    hf : Hf t y ≈ - (y * Δ)
    hf = trans (+-cong (*-cong refl (+-cong qs (-‿cong qt))) (*-cong refl qt))
           (solve 3 (λ y d a → y :* (:- d :+ :- con (+ 0)) :+ a :* con (+ 0) := :- (y :* d)) refl y Δ (nat (suc h)))

------------------------------------------------------------------------
-- The identity

sum-neg : ∀ {n} (F : Fin n → Carrier) → sum (λ k → - F k) ≈ - sum F
sum-neg {n} F = trans (sum-cong-≋ {n} {λ k → - F k} {λ k → (- 1#) * F k} (λ k → solve 1 (λ f → :- f := (:- con (+ 1)) :* f) refl (F k)))
  (trans (sym (*-distribˡ-sum {n} (- 1#) F)) (solve 1 (λ s → (:- con (+ 1)) :* s := :- s) refl (sum F)))

-- Ascending convention V(t) = Π_{l<m}(t_m − t_l) of `Arithmetic.DividedDifference`.
shift-identity : ∀ {a} (t : Vec Carrier a) →
  (e₁ t - tri a) * V t ≈ sum (λ k → lookup t k * V (t [ k ]≔ (lookup t k - 1#)))
shift-identity [] = solve 1 (λ _ → (con (+ 0) :+ :- con (+ 0)) :* con (+ 1) := con (+ 0)) refl 0#
shift-identity (x ∷ []) = solve 1 (λ x → (x :+ con (+ 0) :+ :- (con (+ 0) :+ con (+ 0))) :* (con (+ 1) :* con (+ 1))
  := x :* (con (+ 1) :* con (+ 1)) :+ con (+ 0)) refl x
shift-identity {suc (suc n)} t@(_ ∷ _ ∷ _) = begin
  (e₁ t - tri (suc (suc n))) * V t
    ≈⟨ solve 3 (λ e τ v → (e :+ :- τ) :* v := :- (v :* (τ :+ :- e))) refl (e₁ t) (tri (suc (suc n))) (V t) ⟩
  - (V t * (tri (suc (suc n)) - e₁ t))
    ≈⟨ -‿cong (sym (E-lead (suc n) t _ (Hf t) (H-lead n t))) ⟩
  - E t (Hf t)
    ≈⟨ sym (sum-neg (λ l → sgn (suc n) l * (Hf t (lookup t l) * V (removeAt t l)))) ⟩
  sum (λ l → - (sgn (suc n) l * (Hf t (lookup t l) * V (removeAt t l))))
    ≈⟨ sym (sum-cong-≋ {suc (suc n)} (λ l → node-eq t l)) ⟩
  sum (λ k → lookup t k * V (t [ k ]≔ (lookup t k - 1#))) ∎

------------------------------------------------------------------------
-- Descending convention V(b) = Π_{i<j}(b_i − b_j)

Vd : ∀ {n} → Vec Carrier n → Carrier
Vd [] = 1#
Vd (x ∷ u) = Vd u * prodV (map (λ m → x - m) u)

-- (−1)^{n(n−1)/2}.
ε : ℕ → Carrier
ε ℕ.zero = 1#
ε (suc n) = ε n * sg n

Vd-V : ∀ {n} (t : Vec Carrier n) → Vd t ≈ ε n * V t
Vd-V [] = sym (*-identityˡ 1#)
Vd-V {suc n} (x ∷ u) = trans (*-cong (Vd-V u) (flip-gen (λ m → x - m) (_- x) (λ m → solve 2 (λ x m → x :+ :- m := :- (m :+ :- x)) refl x m) u))
  (solve 4 (λ e v s p → (e :* v) :* (s :* p) := (e :* s) :* (v :* p)) refl (ε n) (V u) (sg n) (prodV (map (_- x) u)))

shift-identity-desc : ∀ {a} (t : Vec Carrier a) →
  (e₁ t - tri a) * Vd t ≈ sum (λ k → lookup t k * Vd (t [ k ]≔ (lookup t k - 1#)))
shift-identity-desc {a} t = begin
  (e₁ t - tri a) * Vd t
    ≈⟨ *-cong refl (Vd-V t) ⟩
  (e₁ t - tri a) * (ε a * V t)
    ≈⟨ solve 3 (λ d e v → d :* (e :* v) := e :* (d :* v)) refl (e₁ t - tri a) (ε a) (V t) ⟩
  ε a * ((e₁ t - tri a) * V t)
    ≈⟨ *-cong refl (shift-identity t) ⟩
  ε a * sum (λ k → lookup t k * V (t [ k ]≔ (lookup t k - 1#)))
    ≈⟨ *-distribˡ-sum {a} (ε a) (λ k → lookup t k * V (t [ k ]≔ (lookup t k - 1#))) ⟩
  sum (λ k → ε a * (lookup t k * V (t [ k ]≔ (lookup t k - 1#))))
    ≈⟨ sum-cong-≋ {a} (λ k → trans (solve 3 (λ e x v → e :* (x :* v) := x :* (e :* v)) refl (ε a) (lookup t k) (V (t [ k ]≔ (lookup t k - 1#))))
                                   (*-cong refl (sym (Vd-V (t [ k ]≔ (lookup t k - 1#)))))) ⟩
  sum (λ k → lookup t k * Vd (t [ k ]≔ (lookup t k - 1#))) ∎
