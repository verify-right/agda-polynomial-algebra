{-# OPTIONS --safe --without-K #-}
-- Cleared divided differences at arbitrary nodes of a commutative ring (QI-1).
--
-- Nodes t = (t₀,…,t_h) and V(t) = Π_{l<m}(t_m − t_l).  For a polynomial f with coefficient vector c (h+1 coefficients, so deg f ≤ h)
--     Σ_l (−1)^{h−l} f(t_l)·V(t ∖ t_l)  =  V(t)·c_h                     (`cleared-divided-difference`)
-- with no inverse of any node difference.  Monomials: Σ_l (−1)^{h−l} t_l^k V(t∖t_l) = [k = h]·V(t) for k ≤ h (`monomial-identity`).
-- Proof, by induction on h with pivot a = t₀ and t = a ∷ u:
--   1. `div`: f(y) = (y − a)·g(y) + f(a) with g of one coefficient fewer and top coefficient c_h.
--   2. (u_l − a)·Π_{m≠l}(u_m − a) = Π_m (u_m − a)  (`delD-factor`), so the (y − a)g part contributes V(t)·c_h by the induction
--      hypothesis for u and g.
--   3. The remainder f(a)·E(t;1) vanishes: Π_{m≠l}(u_m − a) is the value at u_l of a polynomial K of degree < |u| with top
--      coefficient (−1)^{|u|−1} (`KP`, built without division), and the induction hypothesis for K cancels the head term.
-- Reference: classical divided differences; Lang, Algebra, rev. 3rd ed., Ch. IV §1 (Lagrange interpolation).  This is the
-- division-free form: no unit-separated nodes (compare `Arithmetic.VandermondeInverse`).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.DividedDifference {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Integer.Base using (+_)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; _∷ʳ_; map; zipWith; lookup; removeAt)
open import Data.Fin.Base using (zero; suc)
open import Data.Vec.Base using (replicate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; ∑-distrib-+; *-distribˡ-sum)
open import Polynomial.IntegerSolver R using (solve; _:+_; _:*_; _:=_; :-_; con)

------------------------------------------------------------------------
-- Finite sums and the sign (−1)^{h−l}

-- sgn h l = (−1)^{h − l}.
sgn : ∀ h → Fin (suc h) → Carrier
sgn ℕ.zero Fin.zero = 1#
sgn (suc h) Fin.zero = - sgn h Fin.zero
sgn (suc h) (Fin.suc l) = sgn h l

------------------------------------------------------------------------
-- Polynomials as coefficient vectors (Horner evaluation) and their top coefficient

evalV : ∀ {n} → Vec Carrier n → Carrier → Carrier
evalV [] y = 0#
evalV (c ∷ cs) y = c + y * evalV cs y

evalV-+ : ∀ {n} (c d : Vec Carrier n) y → evalV (zipWith _+_ c d) y ≈ evalV c y + evalV d y
evalV-+ [] [] y = sym (+-identityˡ 0#)
evalV-+ (c ∷ cs) (d ∷ ds) y = trans (+-cong refl (trans (*-cong refl (evalV-+ cs ds y)) (distribˡ y _ _)))
  (solve 4 (λ p q r s → (p :+ q) :+ (r :+ s) := (p :+ r) :+ (q :+ s)) refl c d (y * evalV cs y) (y * evalV ds y))

evalV-scale : ∀ {n} a (c : Vec Carrier n) y → evalV (map (a *_) c) y ≈ a * evalV c y
evalV-scale a [] y = sym (zeroʳ a)
evalV-scale a (c ∷ cs) y = trans (+-cong refl (trans (*-cong refl (evalV-scale a cs y)) (solve 3 (λ p q r → q :* (p :* r) := p :* (q :* r)) refl a y (evalV cs y))))
  (sym (distribˡ a c (y * evalV cs y)))

evalV-snoc0 : ∀ {n} (c : Vec Carrier n) y → evalV (c ∷ʳ 0#) y ≈ evalV c y
evalV-snoc0 [] y = trans (+-cong refl (zeroʳ y)) (+-identityʳ 0#)
evalV-snoc0 (c ∷ cs) y = +-cong refl (*-cong refl (evalV-snoc0 cs y))

evalV-cons0 : ∀ {n} (c : Vec Carrier n) y → evalV (0# ∷ c) y ≈ y * evalV c y
evalV-cons0 c y = +-identityˡ _

-- lastD d c : the last entry of c, or d if c is empty.
lastD : ∀ {n} → Carrier → Vec Carrier n → Carrier
lastD d [] = d
lastD d (x ∷ xs) = lastD x xs

top : ∀ {n} → Vec Carrier (suc n) → Carrier
top (x ∷ xs) = lastD x xs

lastD-top : ∀ {n} d (v : Vec Carrier (suc n)) → lastD d v ≡ top v
lastD-top d (x ∷ xs) = ≡.refl

lastD-snoc : ∀ {n} d (c : Vec Carrier n) x → lastD d (c ∷ʳ x) ≡ x
lastD-snoc d [] x = ≡.refl
lastD-snoc d (z ∷ zs) x = lastD-snoc z zs x

lastD-map : ∀ {n} (f : Carrier → Carrier) d (c : Vec Carrier n) → lastD (f d) (map f c) ≡ f (lastD d c)
lastD-map f d [] = ≡.refl
lastD-map f d (z ∷ zs) = lastD-map f z zs

lastD-zip : ∀ {n} (f : Carrier → Carrier → Carrier) d e (c c′ : Vec Carrier n) → lastD (f d e) (zipWith f c c′) ≡ f (lastD d c) (lastD e c′)
lastD-zip f d e [] [] = ≡.refl
lastD-zip f d e (z ∷ zs) (w ∷ ws) = lastD-zip f z w zs ws

top-zip : ∀ {n} f (c c′ : Vec Carrier (suc n)) → top (zipWith f c c′) ≡ f (top c) (top c′)
top-zip f (z ∷ zs) (w ∷ ws) = lastD-zip f z w zs ws

top-map : ∀ {n} f (c : Vec Carrier (suc n)) → top (map f c) ≡ f (top c)
top-map f (z ∷ zs) = lastD-map f z zs

top-snoc : ∀ {n} (c : Vec Carrier n) x → top (c ∷ʳ x) ≡ x
top-snoc [] x = ≡.refl
top-snoc (z ∷ zs) x = lastD-snoc z zs x

top-cons : ∀ {n} x (p : Vec Carrier (suc n)) → top (x ∷ p) ≡ top p
top-cons x (y ∷ ys) = ≡.refl

------------------------------------------------------------------------
-- Division by y − a: f(y) = (y − a)·g(y) + f(a), g of one coefficient fewer with the same top coefficient

≡-≈ : ∀ {x y} → x ≡ y → x ≈ y
≡-≈ ≡.refl = refl

div : ∀ {n} (c : Vec Carrier (suc n)) a → Σ (Vec Carrier n) λ g →
  (∀ y → evalV c y ≈ (y - a) * evalV g y + evalV c a) × (lastD (evalV c a) g ≈ top c)
div (c₀ ∷ []) a = [] , (λ y → solve 3 (λ p q r → p :+ q :* con (+ 0) := (q :+ :- r) :* con (+ 0) :+ (p :+ r :* con (+ 0))) refl c₀ y a)
  , trans (+-cong refl (zeroʳ a)) (+-identityʳ c₀)
div (c₀ ∷ c′@(_ ∷ _)) a with div c′ a
... | g′ , eq , tp = (evalV c′ a ∷ g′)
  , (λ y → trans (+-cong refl (*-cong refl (eq y)))
      (solve 5 (λ p q r s t → p :+ q :* ((q :+ :- r) :* s :+ t) := (q :+ :- r) :* (t :+ q :* s) :+ (p :+ r :* t)) refl c₀ y a (evalV g′ y) (evalV c′ a)))
  , trans tp (≡-≈ (≡.sym (lastD-top c₀ c′)))

------------------------------------------------------------------------
-- Products, the Vandermonde product, the cleared divided difference

prodV : ∀ {n} → Vec Carrier n → Carrier
prodV [] = 1#
prodV (x ∷ xs) = x * prodV xs

-- V(t) = Π_{l<m}(t_m − t_l).
V : ∀ {n} → Vec Carrier n → Carrier
V [] = 1#
V (a ∷ u) = V u * prodV (map (_- a) u)

-- E t f = Σ_l (−1)^{h−l} f(t_l)·V(t ∖ t_l).
E : ∀ {h} → Vec Carrier (suc h) → (Carrier → Carrier) → Carrier
E {h} t f = sum (λ l → sgn h l * (f (lookup t l) * V (removeAt t l)))

-- Π_{m≠l}(w_m − a).
delD : ∀ {n} → Carrier → Vec Carrier n → Fin n → Carrier
delD a (m ∷ w) zero = prodV (map (_- a) w)
delD a (m ∷ w) (suc l) = (m - a) * delD a w l

delD-factor : ∀ {n} a (w : Vec Carrier n) l → (lookup w l - a) * delD a w l ≈ prodV (map (_- a) w)
delD-factor a (m ∷ w) zero = refl
delD-factor a (m ∷ w) (suc l) = trans (solve 3 (λ p q r → p :* (q :* r) := q :* (p :* r)) refl (lookup w l - a) (m - a) (delD a w l))
  (*-cong refl (delD-factor a w l))

delD-remove : ∀ {n} a (u : Vec Carrier (suc n)) l → delD a u l ≈ prodV (map (_- a) (removeAt u l))
delD-remove a (m ∷ []) zero = refl
delD-remove a (m ∷ m′ ∷ w) zero = refl
delD-remove a (m ∷ m′ ∷ w) (suc l) = *-cong refl (delD-remove a (m′ ∷ w) l)

prod-root : ∀ {n} (w : Vec Carrier n) l → prodV (map (λ m → m - lookup w l) w) ≈ 0#
prod-root (m ∷ w) zero = trans (*-cong (-‿inverseʳ m) refl) (zeroˡ _)
prod-root (m ∷ w) (suc l) = trans (*-cong refl (prod-root w l)) (zeroʳ _)

------------------------------------------------------------------------
-- A polynomial K with K(w_l) = Π_{m≠l}(w_m − a), built without division

tgt : ℕ → Carrier → Carrier
tgt ℕ.zero d = d
tgt (suc n) d = sgn n zero

KP : ∀ {n} a (w : Vec Carrier n) → Σ (Vec Carrier n) λ k → Σ (Vec Carrier (suc n)) λ p →
  (∀ y → evalV p y ≈ prodV (map (λ m → m - y) w))
  × (∀ y → (y - a) * evalV k y ≈ prodV (map (_- a) w) - evalV p y)
  × (∀ l → evalV k (lookup w l) ≈ delD a w l)
  × (top p ≈ sgn n zero)
  × (∀ d → lastD d k ≈ tgt n d)
KP a [] = [] , (1# ∷ [])
  , (λ y → trans (+-cong refl (zeroʳ y)) (+-identityʳ 1#))
  , (λ y → solve 2 (λ y a → (y :+ :- a) :* con (+ 0) := con (+ 1) :+ :- (con (+ 1) :+ y :* con (+ 0))) refl y a)
  , (λ ())
  , refl
  , (λ d → refl)
KP {suc n} a (b ∷ w) with KP a w
... | k , p , P1 , P2 , P3 , P4 , P5 = k′ , p′ , P1′ , P2′ , P3′ , P4′ , P5′
  where
  k′ = zipWith _+_ (map ((b - a) *_) (k ∷ʳ 0#)) p
  p′ = zipWith _+_ (map (b *_) (p ∷ʳ 0#)) (map ((- 1#) *_) (0# ∷ p))
  evalk′ : ∀ y → evalV k′ y ≈ (b - a) * evalV k y + evalV p y
  evalk′ y = trans (evalV-+ (map ((b - a) *_) (k ∷ʳ 0#)) p y)
    (+-cong (trans (evalV-scale (b - a) (k ∷ʳ 0#) y) (*-cong refl (evalV-snoc0 k y))) refl)
  evalp′ : ∀ y → evalV p′ y ≈ (b - y) * evalV p y
  evalp′ y = trans (evalV-+ (map (b *_) (p ∷ʳ 0#)) (map ((- 1#) *_) (0# ∷ p)) y)
    (trans (+-cong (trans (evalV-scale b (p ∷ʳ 0#) y) (*-cong refl (evalV-snoc0 p y)))
                   (trans (evalV-scale (- 1#) (0# ∷ p) y) (*-cong refl (evalV-cons0 p y))))
           (solve 3 (λ b y e → b :* e :+ (:- con (+ 1)) :* (y :* e) := (b :+ :- y) :* e) refl b y (evalV p y)))
  P1′ : ∀ y → evalV p′ y ≈ prodV (map (λ m → m - y) (b ∷ w))
  P1′ y = trans (evalp′ y) (*-cong refl (P1 y))
  P2′ : ∀ y → (y - a) * evalV k′ y ≈ prodV (map (_- a) (b ∷ w)) - evalV p′ y
  P2′ y = trans (*-cong refl (evalk′ y))
    (trans (solve 5 (λ y a b ek ep → (y :+ :- a) :* ((b :+ :- a) :* ek :+ ep) := (b :+ :- a) :* ((y :+ :- a) :* ek) :+ (y :+ :- a) :* ep) refl y a b (evalV k y) (evalV p y))
    (trans (+-cong (*-cong refl (P2 y)) refl)
    (trans (solve 5 (λ y a b q ep → (b :+ :- a) :* (q :+ :- ep) :+ (y :+ :- a) :* ep := (b :+ :- a) :* q :+ :- ((b :+ :- y) :* ep)) refl y a b (prodV (map (_- a) w)) (evalV p y))
           (+-cong refl (-‿cong (sym (evalp′ y)))))))
  P3′ : ∀ l → evalV k′ (lookup (b ∷ w) l) ≈ delD a (b ∷ w) l
  P3′ zero = trans (evalk′ b) (trans (+-cong (P2 b) refl)
    (solve 2 (λ q ep → (q :+ :- ep) :+ ep := q) refl (prodV (map (_- a) w)) (evalV p b)))
  P3′ (suc l) = trans (evalk′ (lookup w l)) (trans (+-cong (*-cong refl (P3 l)) (trans (P1 (lookup w l)) (prod-root w l)))
    (+-identityʳ _))
  topp′ : top p′ ≡ b * 0# + (- 1# * top p)
  topp′ = ≡.trans (top-zip _+_ (map (b *_) (p ∷ʳ 0#)) (map ((- 1#) *_) (0# ∷ p)))
    (≡.cong₂ _+_ (≡.trans (top-map (b *_) (p ∷ʳ 0#)) (≡.cong (b *_) (top-snoc p 0#)))
                 (≡.trans (top-map ((- 1#) *_) (0# ∷ p)) (≡.cong ((- 1#) *_) (top-cons 0# p))))
  P4′ : top p′ ≈ sgn (suc n) zero
  P4′ = trans (≡-≈ topp′) (trans (+-cong refl (*-cong refl P4))
    (solve 2 (λ b s → b :* con (+ 0) :+ (:- con (+ 1)) :* s := :- s) refl b (sgn n zero)))
  topk′ : top k′ ≡ (b - a) * 0# + top p
  topk′ = ≡.trans (top-zip _+_ (map ((b - a) *_) (k ∷ʳ 0#)) p) (≡.cong (_+ top p) (≡.trans (top-map ((b - a) *_) (k ∷ʳ 0#)) (≡.cong ((b - a) *_) (top-snoc k 0#))))
  P5′ : ∀ d → lastD d k′ ≈ tgt (suc n) d
  P5′ d = trans (≡-≈ (≡.trans (lastD-top d k′) topk′)) (trans (+-cong (zeroʳ _) P4) (+-identityˡ _))

------------------------------------------------------------------------
-- The cleared divided-difference identity

cleared-divided-difference : ∀ h (t c : Vec Carrier (suc h)) → E t (evalV c) ≈ V t * top c
cleared-divided-difference ℕ.zero (a ∷ []) (c₀ ∷ []) =
  solve 2 (λ c₀ a → con (+ 1) :* ((c₀ :+ a :* con (+ 0)) :* con (+ 1)) :+ con (+ 0) := (con (+ 1) :* con (+ 1)) :* c₀) refl c₀ a
cleared-divided-difference (suc h) (a ∷ u@(y ∷ ys)) c = begin
  E (a ∷ u) f
    ≈⟨ +-cong refl (sum-cong-≋ {x = λ i → S i * (f (F i) * V (a ∷ removeAt u i))} {y = λ i → Rr * A i + fa * B i} termEq) ⟩
  head + sum (λ i → Rr * A i + fa * B i)
    ≈⟨ +-cong refl (∑-distrib-+ (λ i → Rr * A i) (λ i → fa * B i)) ⟩
  head + (sum (λ i → Rr * A i) + sum (λ i → fa * B i))
    ≈⟨ +-cong refl (+-cong (sym (*-distribˡ-sum Rr A)) (sym (*-distribˡ-sum fa B))) ⟩
  head + (Rr * E u (evalV g) + fa * T)
    ≈⟨ +-cong refl (+-cong (*-cong refl (cleared-divided-difference h u g)) (*-cong refl Tk)) ⟩
  head + (Rr * (V u * top g) + fa * (V u * s₀))
    ≈⟨ +-cong refl (+-cong (*-cong refl (*-cong refl (trans (≡-≈ (≡.sym (lastD-top (evalV c a) g))) tp))) refl) ⟩
  head + (Rr * (V u * top c) + fa * (V u * s₀))
    ≈⟨ solve 5 (λ s fa vu r tc → (:- s) :* (fa :* vu) :+ (r :* (vu :* tc) :+ fa :* (vu :* s)) := (vu :* r) :* tc) refl s₀ fa (V u) Rr (top c) ⟩
  (V u * Rr) * top c ∎
  where
  f = evalV c
  fa = evalV c a
  Rr = prodV (map (_- a) u)
  head = sgn (suc h) zero * (fa * V u)
  s₀ = sgn h zero
  gd = div c a
  g = proj₁ gd
  eq = proj₁ (proj₂ gd)
  tp = proj₂ (proj₂ gd)
  kp = KP a u
  k = proj₁ kp
  P3 = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ kp))))
  P5 = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ kp)))))
  S : Fin (suc h) → Carrier
  S = sgn h
  F : Fin (suc h) → Carrier
  F = lookup u
  W : Fin (suc h) → Carrier
  W i = V (removeAt u i)
  D : Fin (suc h) → Carrier
  D = delD a u
  A B : Fin (suc h) → Carrier
  A i = S i * (evalV g (F i) * W i)
  B i = S i * (W i * D i)
  T = sum B
  Tk : T ≈ V u * s₀
  Tk = trans (sum-cong-≋ {x = B} {y = λ i → S i * (evalV k (F i) * W i)} (λ i → *-cong refl (trans (*-comm (W i) (D i)) (*-cong (sym (P3 i)) refl))))
       (trans (cleared-divided-difference h u k)
              (*-cong refl (trans (≡-≈ (≡.sym (lastD-top 0# k))) (P5 0#))))
  termEq : ∀ i → S i * (f (F i) * V (a ∷ removeAt u i)) ≈ Rr * A i + fa * B i
  termEq i = trans (*-cong refl (*-cong refl (*-cong refl (sym (delD-remove a u i)))))
    (trans (*-cong refl (*-cong (eq (F i)) refl))
    (trans (solve 6 (λ s x gF fa w d → s :* (((x :* gF) :+ fa) :* (w :* d)) := (s :* (gF :* w)) :* (x :* d) :+ fa :* (s :* (w :* d)))
              refl (S i) (F i - a) (evalV g (F i)) fa (W i) (D i))
           (+-cong (trans (*-cong refl (delD-factor a u i)) (*-comm _ _)) refl)))

------------------------------------------------------------------------
-- Monomials: Σ_l (−1)^{h−l} t_l^k V(t ∖ t_l) = [k = h]·V(t)

powF : ∀ {n} → Carrier → Fin n → Carrier
powF y zero = 1#
powF y (suc k) = y * powF y k

-- The last index of Fin (suc h).
δlast : ∀ h → Fin (suc h) → Carrier
δlast ℕ.zero zero = 1#
δlast (suc h) zero = 0#
δlast (suc h) (suc k) = δlast h k

unitV : ∀ h → Fin (suc h) → Vec Carrier (suc h)
unitV ℕ.zero zero = 1# ∷ []
unitV (suc h) zero = 1# ∷ replicate (suc h) 0#
unitV (suc h) (suc k) = 0# ∷ unitV h k

evalV-zeros : ∀ n y → evalV (replicate n 0#) y ≈ 0#
evalV-zeros ℕ.zero y = refl
evalV-zeros (suc n) y = trans (+-cong refl (trans (*-cong refl (evalV-zeros n y)) (zeroʳ y))) (+-identityˡ 0#)

lastD-zeros : ∀ n d → lastD d (replicate (suc n) 0#) ≡ 0#
lastD-zeros ℕ.zero d = ≡.refl
lastD-zeros (suc n) d = lastD-zeros n 0#

evalV-unit : ∀ h k y → evalV (unitV h k) y ≈ powF y k
evalV-unit ℕ.zero zero y = trans (+-cong refl (zeroʳ y)) (+-identityʳ 1#)
evalV-unit (suc h) zero y = trans (+-cong refl (trans (*-cong refl (evalV-zeros (suc h) y)) (zeroʳ y))) (+-identityʳ 1#)
evalV-unit (suc h) (suc k) y = trans (+-identityˡ _) (*-cong refl (evalV-unit h k y))

top-unit : ∀ h k → top (unitV h k) ≈ δlast h k
top-unit ℕ.zero zero = refl
top-unit (suc h) zero = ≡-≈ (lastD-zeros h 1#)
top-unit (suc h) (suc k) = trans (≡-≈ (top-cons 0# (unitV h k))) (top-unit h k)

E-cong : ∀ {h} (t : Vec Carrier (suc h)) {f g} → (∀ y → f y ≈ g y) → E t f ≈ E t g
E-cong {h} t {f} {g} e = sum-cong-≋ {x = λ l → sgn h l * (f (lookup t l) * V (removeAt t l))} {y = λ l → sgn h l * (g (lookup t l) * V (removeAt t l))} (λ l → *-cong refl (*-cong (e _) refl))

monomial-identity : ∀ h (t : Vec Carrier (suc h)) (k : Fin (suc h)) → E t (λ y → powF y k) ≈ V t * δlast h k
monomial-identity h t k = trans (E-cong t (λ y → sym (evalV-unit h k y)))
  (trans (cleared-divided-difference h t (unitV h k)) (*-cong refl (top-unit h k)))
