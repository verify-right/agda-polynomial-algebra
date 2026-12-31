{-# OPTIONS --safe --without-K #-}
-- Reciprocal polynomials over a commutative ring.
--
-- `rev n p` = X^n·p(1/X) reverses the coefficients p₀, …, p_n of p. For p and
-- q of degree at most m and n (`Deg≤`):
--   * `rev-*`: rev (m+n) (p·q) = rev m p · rev n q;
--   * `rev-involutive`: rev n (rev n p) = p;
--   * `eval-rev`: if x·y = 1 then (rev n p)(x) = x^n·p(y), so the reciprocal
--     of a root of p is a root of rev n p (`rev-root`).
-- `rev n` is linear (`rev-+`, `rev-·`).
-- Reference: R. Lidl, H. Niederreiter, Finite Fields, 2nd ed., Cambridge
--   University Press, 1997, Definition 3.12.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `Polynomial.reverse_mul`, `Polynomial.eval₂_reverse_mul_pow`
--   (Mathlib/Algebra/Polynomial/Reverse.lean).
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Reciprocal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; 1#; setoid)
private module R = CommutativeRing R
open import Polynomial.ListRing R
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; s≤s; z≤n) renaming (_+_ to _ℕ+_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Relation.Binary.Reasoning.Setoid as SR
private module PR = CommutativeRing polyRing

-- Degree at most n.
Deg≤ : ℕ → Poly → Set ℓ
Deg≤ n p = ∀ i → n < i → coeff p i ≈ 0#

-- X^k·r.
shift : ℕ → Poly → Poly
shift zero r = r
shift (suc k) r = 0# ∷ shift k r

rev : ℕ → Poly → Poly
rev zero p = const (hd p)
rev (suc n) p = rev n (tl p) +ₚ shift (suc n) (const (hd p))

private
  shift-cong′ : ∀ k {p q} → p ≈ₚ q → shift k p ≈ₚ shift k q
  shift-cong′ zero e = e
  shift-cong′ (suc k) e = cons-cong R.refl (shift-cong′ k e)

  shift-+ : ∀ k p q → shift k (p +ₚ q) ≈ₚ shift k p +ₚ shift k q
  shift-+ zero p q = ≈-refl
  shift-+ (suc k) p q = cons-cong (R.sym (R.+-identityʳ 0#)) (shift-+ k p q)

  shift-· : ∀ k a p → shift k (a · p) ≈ₚ a · shift k p
  shift-· zero a p = ≈-refl
  shift-· (suc k) a p = cons-cong (R.sym (R.zeroʳ a)) (shift-· k a p)

  shift-*ˡ : ∀ k p q → shift k p *ₚ q ≈ₚ shift k (p *ₚ q)
  shift-*ˡ zero p q = ≈-refl
  shift-*ˡ (suc k) p q = ≈-trans (shift-* (shift k p) q) (cons-cong R.refl (shift-*ˡ k p q))

  const-cong : ∀ {a b} → a ≈ b → const a ≈ₚ const b
  const-cong e = cons-cong e ≈-refl

  const-+ : ∀ a b → const (a + b) ≈ₚ const a +ₚ const b
  const-+ a b = ≈-refl

  hd-+ : ∀ p q → hd (p +ₚ q) ≈ hd p + hd q
  hd-+ p q = coeff-+ p q zero

  tl-+ : ∀ p q → tl (p +ₚ q) ≈ₚ tl p +ₚ tl q
  tl-+ p q = coeffs λ n → R.trans (coeff-tl (p +ₚ q) n) (R.trans (coeff-+ p q (suc n))
    (R.sym (R.trans (coeff-+ (tl p) (tl q) n) (R.+-cong (coeff-tl p n) (coeff-tl q n)))))

  tl-cong : ∀ {p q} → p ≈ₚ q → tl p ≈ₚ tl q
  tl-cong {p} {q} e = coeffs λ n → R.trans (coeff-tl p n) (R.trans (at e (suc n)) (R.sym (coeff-tl q n)))

  tl-· : ∀ a p → tl (a · p) ≈ₚ a · tl p
  tl-· a [] = ≈-refl
  tl-· a (b ∷ p) = ≈-refl

  hd-· : ∀ a p → hd (a · p) ≈ a * hd p
  hd-· a p = coeff-· a p zero

  deg-tl : ∀ n p → Deg≤ (suc n) p → Deg≤ n (tl p)
  deg-tl n p B i lt = R.trans (coeff-tl p i) (B (suc i) (s≤s lt))

rev-cong : ∀ n {p q} → p ≈ₚ q → rev n p ≈ₚ rev n q
rev-cong zero e = const-cong (at e zero)
rev-cong (suc n) e = +-cong (rev-cong n (tl-cong e)) (shift-cong′ (suc n) (const-cong (at e zero)))

rev-+ : ∀ n p q → rev n (p +ₚ q) ≈ₚ rev n p +ₚ rev n q
rev-+ zero p q = const-cong (hd-+ p q)
rev-+ (suc n) p q = ≈-trans
  (+-cong (≈-trans (rev-cong n (tl-+ p q)) (rev-+ n (tl p) (tl q)))
    (≈-trans (shift-cong′ (suc n) (const-cong (hd-+ p q))) (shift-+ (suc n) (const (hd p)) (const (hd q)))))
  (PS.solve 4 (λ a b c d → (a PS.:+ b) PS.:+ (c PS.:+ d) PS.:= (a PS.:+ c) PS.:+ (b PS.:+ d)) ≈-refl
    (rev n (tl p)) (rev n (tl q)) (shift (suc n) (const (hd p))) (shift (suc n) (const (hd q))))
  where import Polynomial.IntegerSolver polyRing as PS

rev-· : ∀ n a p → rev n (a · p) ≈ₚ a · rev n p
rev-· zero a p = const-cong (hd-· a p)
rev-· (suc n) a p = ≈-trans
  (+-cong (≈-trans (rev-cong n (tl-· a p)) (rev-· n a (tl p)))
    (≈-trans (shift-cong′ (suc n) (const-cong (hd-· a p))) (shift-· (suc n) a (const (hd p)))))
  (≈-sym (·-+ a (rev n (tl p)) (shift (suc n) (const (hd p)))))

private
  rev-zero : ∀ n → rev n [] ≈ₚ []
  rev-zero n = ≈-trans (rev-· n 0# []) (coeffs λ i → R.trans (coeff-· 0# (rev n []) i) (R.zeroˡ _))

  rev-shift : ∀ n p → rev (suc n) (0# ∷ p) ≈ₚ rev n p
  rev-shift n p = ≈-trans (+-cong ≈-refl zeros) (+-identityʳₚ (rev n p))
    where
    zeros : shift (suc n) (const 0#) ≈ₚ []
    zeros = go (suc n)
      where
      go : ∀ k → shift k (const 0#) ≈ₚ []
      go zero = coeffs λ { zero → R.refl ; (suc i) → R.refl }
      go (suc k) = coeffs λ { zero → R.refl ; (suc i) → at (go k) i }

  -- A degree bound below the reversal length gives a factor X.
  rev-step : ∀ n q → Deg≤ n q → rev (suc n) q ≈ₚ (0# ∷ rev n q)
  rev-step zero q B = +-cong (≈-trans (const-cong (R.trans (coeff-tl q zero) (B 1 (s≤s z≤n))))
      (coeffs {q = []} λ { zero → R.refl ; (suc i) → R.refl })) ≈-refl
  rev-step (suc n) q B = ≈-trans (+-cong (rev-step n (tl q) (deg-tl n q B)) ≈-refl)
    (cons-cong (R.+-identityʳ 0#) ≈-refl)

  rev-raise : ∀ j n q → Deg≤ n q → rev (j ℕ+ n) q ≈ₚ shift j (rev n q)
  rev-raise zero n q B = ≈-refl
  rev-raise (suc j) n q B = ≈-trans (rev-step (j ℕ+ n) q (λ i lt → B i (ℕP.≤-<-trans (ℕP.m≤n+m n j) lt)))
    (cons-cong R.refl (rev-raise j n q B))

  const-mul : ∀ a q → const a *ₚ q ≈ₚ a · q
  const-mul a q = ≈-trans (*-comm (const a) q) (*-const q a)

rev-* : ∀ m n p q → Deg≤ m p → Deg≤ n q → rev (m ℕ+ n) (p *ₚ q) ≈ₚ rev m p *ₚ rev n q
rev-* zero n p q Bp Bq = begin
  rev n (p *ₚ q)          ≈⟨ rev-cong n (≈-trans (*-congˡ q p≈) (const-mul (hd p) q)) ⟩
  rev n (hd p · q)        ≈⟨ rev-· n (hd p) q ⟩
  hd p · rev n q          ≈⟨ ≈-sym (const-mul (hd p) (rev n q)) ⟩
  const (hd p) *ₚ rev n q ∎
  where
  open SR PR.setoid
  p≈ : p ≈ₚ const (hd p)
  p≈ = ≈-trans (split p) (cons-cong R.refl (coeffs λ i → R.trans (coeff-tl p i) (Bp (suc i) (s≤s z≤n))))
rev-* (suc m) n p q Bp Bq = begin
  rev (suc (m ℕ+ n)) (p *ₚ q)
    ≈⟨ rev-cong (suc (m ℕ+ n)) (*-congˡ q (split p)) ⟩
  rev (suc (m ℕ+ n)) (a · q +ₚ (0# ∷ p′ *ₚ q))
    ≈⟨ rev-+ (suc (m ℕ+ n)) (a · q) (0# ∷ p′ *ₚ q) ⟩
  rev (suc (m ℕ+ n)) (a · q) +ₚ rev (suc (m ℕ+ n)) (0# ∷ p′ *ₚ q)
    ≈⟨ +-cong first (≈-trans (rev-shift (m ℕ+ n) (p′ *ₚ q)) (rev-* m n p′ q (deg-tl m p Bp) Bq)) ⟩
  shift (suc m) (const a) *ₚ rev n q +ₚ rev m p′ *ₚ rev n q
    ≈⟨ +-comm (shift (suc m) (const a) *ₚ rev n q) (rev m p′ *ₚ rev n q) ⟩
  rev m p′ *ₚ rev n q +ₚ shift (suc m) (const a) *ₚ rev n q
    ≈⟨ ≈-sym (*-distribʳ (rev m p′) (shift (suc m) (const a)) (rev n q)) ⟩
  rev (suc m) p *ₚ rev n q ∎
  where
  open SR PR.setoid
  a = hd p
  p′ = tl p
  first : rev (suc (m ℕ+ n)) (a · q) ≈ₚ shift (suc m) (const a) *ₚ rev n q
  first = ≈-trans (rev-· (suc (m ℕ+ n)) a q)
    (≈-trans (·-cong R.refl (rev-raise (suc m) n q Bq))
    (≈-trans (≈-sym (shift-· (suc m) a (rev n q)))
    (≈-trans (shift-cong′ (suc m) (≈-sym (const-mul a (rev n q))))
    (≈-sym (shift-*ˡ (suc m) (const a) (rev n q))))))

private
  -- The reversal of X^k is 1.
  rev-power : ∀ k a → rev k (shift k (const a)) ≈ₚ const a
  rev-power zero a = ≈-refl
  rev-power (suc k) a = ≈-trans (rev-shift k (shift k (const a))) (rev-power k a)

  deg-shift : ∀ k a → Deg≤ k (shift k (const a))
  deg-shift zero a (suc i) _ = R.refl
  deg-shift (suc k) a (suc i) (s≤s lt) = deg-shift k a i lt

rev-degree : ∀ n p → Deg≤ n (rev n p)
rev-degree zero p (suc i) _ = R.refl
rev-degree (suc n) p i lt = R.trans (coeff-+ (rev n (tl p)) (shift (suc n) (const (hd p))) i)
  (R.trans (R.+-cong (rev-degree n (tl p) i (ℕP.<-trans (ℕP.n<1+n n) lt)) (deg-shift (suc n) (hd p) i lt))
    (R.+-identityʳ 0#))

rev-involutive : ∀ n p → Deg≤ n p → rev n (rev n p) ≈ₚ p
rev-involutive zero p B = ≈-sym (≈-trans (split p)
  (cons-cong R.refl (coeffs λ i → R.trans (coeff-tl p i) (B (suc i) (s≤s z≤n)))))
rev-involutive (suc n) p B = begin
  rev (suc n) (rev n (tl p) +ₚ shift (suc n) (const (hd p)))
    ≈⟨ rev-+ (suc n) (rev n (tl p)) (shift (suc n) (const (hd p))) ⟩
  rev (suc n) (rev n (tl p)) +ₚ rev (suc n) (shift (suc n) (const (hd p)))
    ≈⟨ +-cong (≈-trans (rev-step n (rev n (tl p)) (rev-degree n (tl p)))
                 (cons-cong R.refl (rev-involutive n (tl p) (deg-tl n p B))))
              (rev-power (suc n) (hd p)) ⟩
  (0# ∷ tl p) +ₚ const (hd p)
    ≈⟨ cons-cong (R.+-identityˡ (hd p)) (+-identityʳₚ (tl p)) ⟩
  hd p ∷ tl p
    ≈⟨ ≈-sym (split p) ⟩
  p ∎
  where open SR PR.setoid

power : Carrier → ℕ → Carrier
power x zero = 1#
power x (suc n) = x * power x n

private
  eval-shift : ∀ k a x → eval (shift k (const a)) x ≈ power x k * a
  eval-shift zero a x = solve 2 (λ a x → a :+ x :* con (+ 0) := con (+ 1) :* a) R.refl a x
  eval-shift (suc k) a x = R.trans (R.+-identityˡ _)
    (R.trans (R.*-congˡ (eval-shift k a x)) (R.sym (R.*-assoc x (power x k) a)))

  eval-split : ∀ p y → eval p y ≈ hd p + y * eval (tl p) y
  eval-split p y = eval-cong y (split p)

eval-rev : ∀ n p x y → x * y ≈ 1# → Deg≤ n p → eval (rev n p) x ≈ power x n * eval p y
eval-rev zero p x y xy B = R.trans (solve 2 (λ a x → a :+ x :* con (+ 0) := con (+ 1) :* a) R.refl (hd p) x)
  (R.*-congˡ (R.sym value))
  where
  value : eval p y ≈ hd p
  value = R.trans (eval-split p y)
    (R.trans (R.+-congˡ (R.trans (R.*-congˡ (eval-zero {tl p} y (coeffs λ i → R.trans (coeff-tl p i) (B (suc i) (s≤s z≤n))))) (R.zeroʳ y)))
    (R.+-identityʳ (hd p)))
eval-rev (suc n) p x y xy B = begin
  eval (rev n (tl p) +ₚ shift (suc n) (const (hd p))) x
    ≈⟨ eval-+ (rev n (tl p)) (shift (suc n) (const (hd p))) x ⟩
  eval (rev n (tl p)) x + eval (shift (suc n) (const (hd p))) x
    ≈⟨ R.+-cong (eval-rev n (tl p) x y xy (deg-tl n p B)) (eval-shift (suc n) (hd p) x) ⟩
  u * e + (x * u) * hd p
    ≈⟨ R.+-congʳ (R.trans (R.sym (R.*-identityˡ (u * e))) (R.*-congʳ (R.sym xy))) ⟩
  (x * y) * (u * e) + (x * u) * hd p
    ≈⟨ solve 5 (λ x y u e a → (x :* y) :* (u :* e) :+ (x :* u) :* a := (x :* u) :* (a :+ y :* e)) R.refl x y u e (hd p) ⟩
  (x * u) * (hd p + y * e)
    ≈⟨ R.*-congˡ (R.sym (eval-split p y)) ⟩
  (x * u) * eval p y ∎
  where
  open SR setoid
  u = power x n
  e = eval (tl p) y

rev-root : ∀ n p x y → x * y ≈ 1# → Deg≤ n p → eval p y ≈ 0# → eval (rev n p) x ≈ 0#
rev-root n p x y xy B z = R.trans (eval-rev n p x y xy B) (R.trans (R.*-congˡ z) (R.zeroʳ _))
