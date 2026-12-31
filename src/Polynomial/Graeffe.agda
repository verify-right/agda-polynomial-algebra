{-# OPTIONS --safe --without-K #-}
-- The Graeffe (root-squaring) step over a commutative ring.
--
-- Write P(T) = E(T²) + T·O(T²) and put G(U) = E(U)² − U·O(U)² (`graeffe`). Then
--   `graeffe-identity`:  G(T²) = P(T)·P(−T);
--   `powerSum-graeffe`:  a_n(G) = a_{2n}(P) when P(0) = 1, for the power sums of `Polynomial.PowerSumRecursion`;
--   `powerSum-iterate`:  a_n(Gᵏ P) = a_{2^k n}(P);
--   `graeffe-factors`:   the factors 1 − α_i T become 1 − α_i² U.
-- 2 is never cancelled, so all statements hold in characteristic two.
-- The step computes power sums without a splitting field; by itself it gives no bound on the moduli of the roots.
-- Reference: A. S. Householder, "Dandelin, Lobačevskiĭ, or Graeffe?", American Mathematical Monthly 66 (1959),
-- 464–466, https://doi.org/10.2307/2310626.
open import Algebra.Bundles using (CommutativeRing)
module Polynomial.Graeffe {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
import Relation.Binary.PropositionalEquality.Core as ≡
open import Polynomial.ListRing R
  hiding (+-comm; +-cong; +-assoc; *-cong; *-congˡ; *-congʳ; *-assoc; *-comm; *-distribˡ; *-distribʳ; *-identityˡ; *-identityʳ)
open import Polynomial.PowerSumRecursion R
open CommutativeRing R hiding (zero)
open import Algebra.Properties.Ring ring using (-‿+-comm; -0#≈0#; -‿involutive; -‿distribˡ-*; -‿distribʳ-*)
import Algebra.Properties.Ring
import Relation.Binary.Reasoning.Setoid setoid as ≈-Reasoning

private
  module P = CommutativeRing polyRing
  module PL = Algebra.Properties.Ring (CommutativeRing.ring polyRing)
  module PR where
    open import Relation.Binary.Reasoning.Setoid P.setoid public
  open import Polynomial.IntegerSolver polyRing using (solve; _:=_; _:+_; _:*_; :-_)

------------------------------------------------------------------------
-- Even and odd parts, substitution of T² and of −T.

evens odds : Poly → Poly
evens [] = []
evens (a ∷ p) = a ∷ odds p
odds [] = []
odds (a ∷ p) = evens p

dilate : Poly → Poly
dilate [] = []
dilate (a ∷ p) = a ∷ 0# ∷ dilate p

negateVar : Poly → Poly
negateVar [] = []
negateVar (a ∷ p) = a ∷ (-ₚ negateVar p)

graeffe : Poly → Poly
graeffe p = evens p *ₚ evens p +ₚ (-ₚ (0# ∷ odds p *ₚ odds p))

coeff-evens : ∀ p n → coeff (evens p) n ≈ coeff p (2 ℕ.* n)
coeff-odds : ∀ p n → coeff (odds p) n ≈ coeff p (suc (2 ℕ.* n))
coeff-evens [] n = refl
coeff-evens (a ∷ p) zero = refl
coeff-evens (a ∷ p) (suc n) =
  trans (coeff-odds p n) (reflexive (≡.cong (coeff p) (≡.sym (NP.+-suc n (n ℕ.+ 0)))))
coeff-odds [] n = refl
coeff-odds (a ∷ p) n = coeff-evens p n

evens-cong : ∀ {p q} → p ≈ₚ q → evens p ≈ₚ evens q
evens-cong {p} {q} e = coeffs λ n → trans (coeff-evens p n) (trans (at e _) (sym (coeff-evens q n)))

odds-cong : ∀ {p q} → p ≈ₚ q → odds p ≈ₚ odds q
odds-cong {p} {q} e = coeffs λ n → trans (coeff-odds p n) (trans (at e _) (sym (coeff-odds q n)))

graeffe-cong : ∀ {p q} → p ≈ₚ q → graeffe p ≈ₚ graeffe q
graeffe-cong e = P.+-cong (P.*-cong (evens-cong e) (evens-cong e))
  (neg-cong (cons-cong refl (P.*-cong (odds-cong e) (odds-cong e))))

------------------------------------------------------------------------
-- `dilate` is an injective ring homomorphism; `negateVar` is multiplicative.

evens-dilate : ∀ p → evens (dilate p) ≈ₚ p
odds-dilate : ∀ p → odds (dilate p) ≈ₚ []
evens-dilate [] = ≈-refl
evens-dilate (a ∷ p) = cons-cong refl (evens-dilate p)
odds-dilate [] = ≈-refl
odds-dilate (a ∷ p) = ≈-trans (cons-cong refl (odds-dilate p)) (≈-sym (split []))

dilate-injective : ∀ {p q} → dilate p ≈ₚ dilate q → p ≈ₚ q
dilate-injective {p} {q} e =
  ≈-trans (≈-sym (evens-dilate p)) (≈-trans (evens-cong e) (evens-dilate q))

dilate-+ : ∀ p q → dilate (p +ₚ q) ≈ₚ dilate p +ₚ dilate q
dilate-+ [] q = ≈-refl
dilate-+ (a ∷ p) [] = ≈-refl
dilate-+ (a ∷ p) (b ∷ q) = cons-cong refl (cons-cong (sym (+-identityˡ 0#)) (dilate-+ p q))

dilate-· : ∀ a p → dilate (a · p) ≈ₚ a · dilate p
dilate-· a [] = ≈-refl
dilate-· a (b ∷ p) = cons-cong refl (cons-cong (sym (zeroʳ a)) (dilate-· a p))

dilate-cong : ∀ {p q} → p ≈ₚ q → dilate p ≈ₚ dilate q
dilate-cong {[]} {[]} e = ≈-refl
dilate-cong {[]} {b ∷ q} e = ≈-sym (≈-trans
  (cons-cong (sym (at e 0)) (cons-cong refl (≈-sym (dilate-cong {[]} {q} (coeffs λ n → at e (suc n))))))
  (≈-trans (cons-cong refl (≈-sym (split []))) (≈-sym (split []))))
dilate-cong {a ∷ p} {[]} e =
  ≈-trans (cons-cong (at e 0) (cons-cong refl (dilate-cong {p} {[]} (coeffs λ n → at e (suc n)))))
    (≈-trans (cons-cong refl (≈-sym (split []))) (≈-sym (split [])))
dilate-cong {a ∷ p} {b ∷ q} e =
  cons-cong (at e 0) (cons-cong refl (dilate-cong {p} {q} (coeffs λ n → at e (suc n))))

dilate-neg : ∀ p → dilate (-ₚ p) ≈ₚ -ₚ dilate p
dilate-neg p = ≈-trans (dilate-cong (neg-· p)) (≈-trans (dilate-· (- 1#) p) (≈-sym (neg-· (dilate p))))

dilate-shift : ∀ p → dilate (0# ∷ p) ≈ₚ X *ₚ (X *ₚ dilate p)
dilate-shift p = ≈-sym (≈-trans (P.*-congˡ {X} (X-shift (dilate p))) (X-shift (0# ∷ dilate p)))

dilate-* : ∀ p q → dilate (p *ₚ q) ≈ₚ dilate p *ₚ dilate q
dilate-* [] q = ≈-refl
dilate-* (a ∷ p) q = begin
  dilate (a · q +ₚ (0# ∷ p *ₚ q))
    ≈⟨ dilate-+ (a · q) (0# ∷ p *ₚ q) ⟩
  dilate (a · q) +ₚ (0# ∷ 0# ∷ dilate (p *ₚ q))
    ≈⟨ P.+-cong (dilate-· a q) (cons-cong refl (cons-cong refl (dilate-* p q))) ⟩
  a · dilate q +ₚ (0# ∷ 0# ∷ dilate p *ₚ dilate q)
    ≈⟨ P.+-congˡ {a · dilate q} (cons-cong refl (≈-sym (shift-* (dilate p) (dilate q)))) ⟩
  a · dilate q +ₚ (0# ∷ (0# ∷ dilate p) *ₚ dilate q) ∎
  where open PR

-- P(T) = E(T²) + T·O(T²).
decompose : ∀ p → p ≈ₚ dilate (evens p) +ₚ X *ₚ dilate (odds p)
decompose p = ≈-trans (go p) (P.+-congˡ {dilate (evens p)} (≈-sym (X-shift (dilate (odds p)))))
  where
  go : ∀ p → p ≈ₚ dilate (evens p) +ₚ (0# ∷ dilate (odds p))
  go [] = split []
  go (a ∷ p) = cons-cong (sym (+-identityʳ a))
    (≈-trans (go p) (P.+-comm (dilate (evens p)) (0# ∷ dilate (odds p))))

negateVar-decompose : ∀ p → negateVar p ≈ₚ dilate (evens p) +ₚ (-ₚ (X *ₚ dilate (odds p)))
negateVar-decompose p =
  ≈-trans (go p) (P.+-congˡ {dilate (evens p)} (neg-cong (≈-sym (X-shift (dilate (odds p))))))
  where
  go : ∀ p → negateVar p ≈ₚ dilate (evens p) +ₚ (-ₚ (0# ∷ dilate (odds p)))
  go [] = ≈-sym (≈-trans (cons-cong -0#≈0# (≈-refl {[]})) (≈-sym (split [])))
  go (a ∷ p) = cons-cong (sym (trans (+-congˡ -0#≈0#) (+-identityʳ a)))
    (≈-trans (neg-cong (go p))
    (≈-trans (≈-sym (PL.-‿+-comm (dilate (evens p)) (-ₚ (0# ∷ dilate (odds p)))))
    (≈-trans (P.+-congˡ { -ₚ dilate (evens p)} (PL.-‿involutive (0# ∷ dilate (odds p))))
             (P.+-comm (-ₚ dilate (evens p)) (0# ∷ dilate (odds p))))))

dilate-graeffe-split : ∀ p → dilate (graeffe p) ≈ₚ
  dilate (evens p) *ₚ dilate (evens p) +ₚ (-ₚ (X *ₚ (X *ₚ (dilate (odds p) *ₚ dilate (odds p)))))
dilate-graeffe-split p = ≈-trans (dilate-+ (E *ₚ E) (-ₚ (0# ∷ O *ₚ O)))
  (P.+-cong (dilate-* E E) (≈-trans (dilate-neg (0# ∷ O *ₚ O))
    (neg-cong (≈-trans (dilate-shift (O *ₚ O)) (P.*-congˡ {X} (P.*-congˡ {X} (dilate-* O O)))))))
  where
  E = evens p
  O = odds p

-- G(T²) = P(T)·P(−T).
graeffe-identity : ∀ p → dilate (graeffe p) ≈ₚ p *ₚ negateVar p
graeffe-identity p = ≈-sym (begin
  p *ₚ negateVar p
    ≈⟨ P.*-cong (decompose p) (negateVar-decompose p) ⟩
  (e +ₚ X *ₚ o) *ₚ (e +ₚ (-ₚ (X *ₚ o)))
    ≈⟨ solve 3 (λ e o x → (e :+ x :* o) :* (e :+ (:- (x :* o))) := e :* e :+ (:- (x :* (x :* (o :* o))))) ≈-refl e o X ⟩
  e *ₚ e +ₚ (-ₚ (X *ₚ (X *ₚ (o *ₚ o))))
    ≈⟨ dilate-graeffe-split p ⟨
  dilate (graeffe p) ∎)
  where
  open PR
  e = dilate (evens p)
  o = dilate (odds p)

------------------------------------------------------------------------
-- The step on power sums.

θ-dilate : ∀ p → θ (dilate p) ≈ₚ dilate (θ p) +ₚ dilate (θ p)
θ-dilate [] = ≈-refl
θ-dilate (a ∷ p) = cons-cong (sym (+-identityˡ 0#)) (begin
  (0# ∷ dilate p) +ₚ (0# ∷ (dilate p +ₚ θ (dilate p)))
    ≈⟨ cons-cong (+-identityˡ 0#) (begin
         dilate p +ₚ (dilate p +ₚ θ (dilate p))
           ≈⟨ P.+-congˡ {dilate p} (P.+-congˡ {dilate p} (θ-dilate p)) ⟩
         dilate p +ₚ (dilate p +ₚ (dilate (θ p) +ₚ dilate (θ p)))
           ≈⟨ solve 2 (λ a b → a :+ (a :+ (b :+ b)) := (a :+ b) :+ (a :+ b)) ≈-refl (dilate p) (dilate (θ p)) ⟩
         (dilate p +ₚ dilate (θ p)) +ₚ (dilate p +ₚ dilate (θ p))
           ≈⟨ P.+-cong (≈-sym (dilate-+ p (θ p))) (≈-sym (dilate-+ p (θ p))) ⟩
         dilate (p +ₚ θ p) +ₚ dilate (p +ₚ θ p) ∎) ⟩
  0# ∷ (dilate (p +ₚ θ p) +ₚ dilate (p +ₚ θ p))
    ≈⟨ cons-cong (sym (+-identityˡ 0#)) ≈-refl ⟩
  (0# ∷ dilate (p +ₚ θ p)) +ₚ (0# ∷ dilate (p +ₚ θ p)) ∎)
  where open PR

private
  θ-Xmul : ∀ p → θ (X *ₚ p) ≈ₚ X *ₚ (p +ₚ θ p)
  θ-Xmul p = ≈-trans (θ-cong (X-shift p)) (≈-sym (X-shift (p +ₚ θ p)))

-- The odd part of T·P′(T)·P(−T).
oddPart : Poly → Poly
oddPart p = (odds p +ₚ (θ (odds p) +ₚ θ (odds p))) *ₚ evens p +ₚ (-ₚ ((θ (evens p) +ₚ θ (evens p)) *ₚ odds p))

-- The even part of T·P′(T)·P(−T) is U·G′(U).
θ-split : ∀ p → θ p *ₚ negateVar p ≈ₚ dilate (θ (graeffe p)) +ₚ X *ₚ dilate (oddPart p)
θ-split p = begin
  θ p *ₚ negateVar p
    ≈⟨ P.*-cong left (negateVar-decompose p) ⟩
  ((e′ +ₚ e′) +ₚ X *ₚ (o +ₚ (o′ +ₚ o′))) *ₚ (e +ₚ (-ₚ (X *ₚ o)))
    ≈⟨ solve 5 (λ e o e′ o′ x →
         ((e′ :+ e′) :+ x :* (o :+ (o′ :+ o′))) :* (e :+ (:- (x :* o)))
         := ((e′ :* e :+ e′ :* e) :+ (:- (x :* (x :* (o :* o :+ (o′ :* o :+ o′ :* o))))))
              :+ x :* ((o :+ (o′ :+ o′)) :* e :+ (:- ((e′ :+ e′) :* o))))
         ≈-refl e o e′ o′ X ⟩
  _
    ≈⟨ P.+-cong even odd ⟨
  dilate (θ (graeffe p)) +ₚ X *ₚ dilate (oddPart p) ∎
  where
  open PR
  E = evens p
  O = odds p
  e = dilate E
  o = dilate O
  e′ = dilate (θ E)
  o′ = dilate (θ O)

  left : θ p ≈ₚ (e′ +ₚ e′) +ₚ X *ₚ (o +ₚ (o′ +ₚ o′))
  left = ≈-trans (θ-cong (decompose p)) (≈-trans (θ-+ e (X *ₚ o))
    (P.+-cong (θ-dilate E) (≈-trans (θ-Xmul o) (P.*-congˡ {X} (P.+-congˡ {o} (θ-dilate O))))))

  G-expanded : θ (graeffe p) ≈ₚ
    (θ E *ₚ E +ₚ E *ₚ θ E) +ₚ (-ₚ (0# ∷ (O *ₚ O +ₚ (θ O *ₚ O +ₚ O *ₚ θ O))))
  G-expanded = ≈-trans (θ-+ (E *ₚ E) (-ₚ (0# ∷ O *ₚ O)))
    (P.+-cong (θ-* E E) (≈-trans (θ-neg (0# ∷ O *ₚ O))
      (neg-cong (cons-cong refl (P.+-congˡ {O *ₚ O} (θ-* O O))))))

  even : dilate (θ (graeffe p)) ≈ₚ
    (e′ *ₚ e +ₚ e′ *ₚ e) +ₚ (-ₚ (X *ₚ (X *ₚ (o *ₚ o +ₚ (o′ *ₚ o +ₚ o′ *ₚ o)))))
  even = ≈-trans (dilate-cong G-expanded) (≈-trans (dilate-+ (θ E *ₚ E +ₚ E *ₚ θ E) _)
    (P.+-cong
      (≈-trans (dilate-+ (θ E *ₚ E) (E *ₚ θ E))
        (P.+-cong (dilate-* (θ E) E) (≈-trans (dilate-* E (θ E)) (P.*-comm e e′))))
      (≈-trans (dilate-neg (0# ∷ W)) (neg-cong (≈-trans (dilate-shift W)
        (P.*-congˡ {X} (P.*-congˡ {X} expand)))))))
    where
    W = O *ₚ O +ₚ (θ O *ₚ O +ₚ O *ₚ θ O)
    expand : dilate W ≈ₚ o *ₚ o +ₚ (o′ *ₚ o +ₚ o′ *ₚ o)
    expand = ≈-trans (dilate-+ (O *ₚ O) _) (P.+-cong (dilate-* O O)
      (≈-trans (dilate-+ (θ O *ₚ O) (O *ₚ θ O))
        (P.+-cong (dilate-* (θ O) O) (≈-trans (dilate-* O (θ O)) (P.*-comm o o′)))))

  odd : X *ₚ dilate (oddPart p) ≈ₚ X *ₚ ((o +ₚ (o′ +ₚ o′)) *ₚ e +ₚ (-ₚ ((e′ +ₚ e′) *ₚ o)))
  odd = P.*-congˡ {X} (≈-trans (dilate-+ ((O +ₚ (θ O +ₚ θ O)) *ₚ E) _)
    (P.+-cong
      (≈-trans (dilate-* (O +ₚ (θ O +ₚ θ O)) E)
        (P.*-congʳ (≈-trans (dilate-+ O _) (P.+-congˡ {o} (dilate-+ (θ O) (θ O))))))
      (≈-trans (dilate-neg ((θ E +ₚ θ E) *ₚ O))
        (neg-cong (≈-trans (dilate-* (θ E +ₚ θ E) O) (P.*-congʳ (dilate-+ (θ E) (θ E))))))))

evens-θ : ∀ p → evens (θ p *ₚ negateVar p) ≈ₚ θ (graeffe p)
evens-θ p = begin
  evens (θ p *ₚ negateVar p)
    ≈⟨ evens-cong (≈-trans (θ-split p) (P.+-congˡ {dilate G′} (X-shift (dilate W)))) ⟩
  evens (dilate G′ +ₚ (0# ∷ dilate W))
    ≈⟨ evens-+ (dilate G′) (0# ∷ dilate W) ⟩
  evens (dilate G′) +ₚ (0# ∷ odds (dilate W))
    ≈⟨ P.+-cong (evens-dilate G′) (≈-trans (cons-cong refl (odds-dilate W)) (≈-sym (split []))) ⟩
  G′ +ₚ []
    ≈⟨ P.+-identityʳ G′ ⟩
  G′ ∎
  where
  open PR
  G′ = θ (graeffe p)
  W = oddPart p
  evens-+ : ∀ p q → evens (p +ₚ q) ≈ₚ evens p +ₚ evens q
  evens-+ p q = coeffs λ n → trans (coeff-evens (p +ₚ q) n) (trans (coeff-+ p q _)
    (sym (trans (coeff-+ (evens p) (evens q) n) (+-cong (coeff-evens p n) (coeff-evens q n)))))

-- The even coefficients of P(T²) ⊛ s.
⊛-dilate : ∀ q s n → (dilate q ⊛ s) (2 ℕ.* n) ≈ (q ⊛ (λ m → s (2 ℕ.* m))) n
⊛-dilate [] s n = refl
⊛-dilate (a ∷ q) s zero = refl
⊛-dilate (a ∷ q) s (suc n) = ≡.subst (λ m → (dilate (a ∷ q) ⊛ s) m ≈ a * s m + (q ⊛ (λ k → s (2 ℕ.* k))) n)
  (≡.sym (NP.*-suc 2 n))
  (+-congˡ (trans (+-congʳ (zeroˡ _)) (trans (+-identityˡ _) (⊛-dilate q s n))))

hd-graeffe : ∀ p → hd p ≈ 1# → hd (graeffe p) ≈ 1#
hd-graeffe p h = trans (sym (coeff-evens-dilate (graeffe p)))
  (trans (at (graeffe-identity p) 0) (trans (sym (⊛-coeff p (negateVar p) 0))
  (trans (⊛-hd p (coeff (negateVar p)) 0) (trans (+-identityʳ _)
  (trans (*-cong h (trans (hd-negateVar p) h)) (*-identityˡ 1#))))))
  where
  coeff-evens-dilate : ∀ q → coeff (dilate q) 0 ≈ hd q
  coeff-evens-dilate [] = refl
  coeff-evens-dilate (a ∷ q) = refl
  hd-negateVar : ∀ q → hd (negateVar q) ≈ hd q
  hd-negateVar [] = refl
  hd-negateVar (a ∷ q) = refl

-- a_n(G) = a_{2n}(P).
powerSum-graeffe : ∀ p → hd p ≈ 1# → ∀ n → powerSum (graeffe p) n ≈ powerSum p (2 ℕ.* n)
powerSum-graeffe p h n = sym (powerSum-unique (graeffe p) (hd-graeffe p h) eq n)
  where
  s = powerSum p
  q = negateVar p

  whole : ∀ m → (dilate (graeffe p) ⊛ s) m ≈ - coeff (θ p *ₚ q) m
  whole m = begin
    (dilate (graeffe p) ⊛ s) m   ≈⟨ ⊛-congᵖ s (≈-trans (graeffe-identity p) (P.*-comm p q)) m ⟩
    ((q *ₚ p) ⊛ s) m             ≈⟨ ⊛-assoc q p s m ⟩
    (q ⊛ (p ⊛ s)) m              ≈⟨ ⊛-congˢ q (logDerivative p h) m ⟩
    (q ⊛ (λ k → - coeff (θ p) k)) m ≈⟨ ⊛-negˢ q (coeff (θ p)) m ⟩
    - (q ⊛ coeff (θ p)) m        ≈⟨ -‿cong (⊛-coeff q (θ p) m) ⟩
    - coeff (q *ₚ θ p) m         ≈⟨ -‿cong (at (P.*-comm q (θ p)) m) ⟩
    - coeff (θ p *ₚ q) m         ∎
    where open ≈-Reasoning

  eq : ∀ n → (graeffe p ⊛ (λ m → s (2 ℕ.* m))) n ≈ - coeff (θ (graeffe p)) n
  eq n = trans (sym (⊛-dilate (graeffe p) s n)) (trans (whole (2 ℕ.* n))
    (-‿cong (trans (sym (coeff-evens (θ p *ₚ q) n)) (at (evens-θ p) n))))

iterate : ℕ → Poly → Poly
iterate zero p = p
iterate (suc k) p = iterate k (graeffe p)

powerSum-iterate : ∀ k p → hd p ≈ 1# → ∀ n → powerSum (iterate k p) n ≈ powerSum p (2 ^ k ℕ.* n)
powerSum-iterate zero p h n = reflexive (≡.cong (powerSum p) (≡.sym (NP.*-identityˡ n)))
powerSum-iterate (suc k) p h n = trans (powerSum-iterate k (graeffe p) (hd-graeffe p h) n)
  (trans (powerSum-graeffe p h (2 ^ k ℕ.* n)) (reflexive (≡.cong (powerSum p) (≡.sym (NP.*-assoc 2 (2 ^ k) n)))))

------------------------------------------------------------------------
-- Factorisations.

negateVar-mul : ∀ p q → negateVar (p *ₚ q) ≈ₚ negateVar p *ₚ negateVar q
negateVar-mul p q = ≈-trans (negateVar-as (p *ₚ q))
  (≈-trans (flip-* p q) (≈-sym (P.*-cong (negateVar-as p) (negateVar-as q))))
  where
  -- negateVar is evaluation at −X.
  flip : Poly → Poly
  flip [] = []
  flip (a ∷ p) = const a +ₚ (-ₚ X) *ₚ flip p

  negateVar-as : ∀ p → negateVar p ≈ₚ flip p
  negateVar-as [] = ≈-refl
  negateVar-as (a ∷ p) = ≈-trans (cons-cong (sym (+-identityʳ a)) (≈-refl { -ₚ negateVar p}))
    (P.+-congˡ {const a} (≈-sym (≈-trans
      (≈-sym (PL.-‿distribˡ-* X (flip p)))
      (≈-trans (neg-cong (X-shift (flip p)))
        (cons-cong -0#≈0# (neg-cong (≈-sym (negateVar-as p))))))))

  module S = Substitution P.semiring {φ = const}
    (record { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ e → cons-cong e ≈-refl }
          ; homo = λ a b → ≈-refl }
        ; ε-homo = ≈-sym (split []) }
      ; *-homo = λ a b → ≈-sym (≈-trans (*-const (const a) b) (cons-cong (*-comm b a) ≈-refl)) }
    ; 1#-homo = ≈-refl })
    (-ₚ X) (λ a → P.*-comm (const a) (-ₚ X)) {h = flip}
    (record { on-[] = ≈-refl ; on-∷ = λ a p → ≈-refl })

  flip-* : ∀ p q → flip (p *ₚ q) ≈ₚ flip p *ₚ flip q
  flip-* = S.*-homo

graeffe-* : ∀ p q → graeffe (p *ₚ q) ≈ₚ graeffe p *ₚ graeffe q
graeffe-* p q = dilate-injective (begin
  dilate (graeffe (p *ₚ q))                          ≈⟨ graeffe-identity (p *ₚ q) ⟩
  (p *ₚ q) *ₚ negateVar (p *ₚ q)                     ≈⟨ P.*-congˡ {p *ₚ q} (negateVar-mul p q) ⟩
  (p *ₚ q) *ₚ (negateVar p *ₚ negateVar q)
    ≈⟨ solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) ≈-refl p q (negateVar p) (negateVar q) ⟩
  (p *ₚ negateVar p) *ₚ (q *ₚ negateVar q)           ≈⟨ P.*-cong (graeffe-identity p) (graeffe-identity q) ⟨
  dilate (graeffe p) *ₚ dilate (graeffe q)           ≈⟨ dilate-* (graeffe p) (graeffe q) ⟨
  dilate (graeffe p *ₚ graeffe q) ∎)
  where open PR

-- 1 − α T becomes 1 − α² U.
graeffe-linear : ∀ α → graeffe (linear α) ≈ₚ linear (α * α)
graeffe-linear α = cons-cong (trans (+-cong (trans (+-identityʳ _) (*-identityˡ 1#)) -0#≈0#) (+-identityʳ 1#))
  (cons-cong (-‿cong (trans (+-identityʳ _) (trans (sym (-‿distribˡ-* α (- α)))
    (trans (-‿cong (sym (-‿distribʳ-* α α))) (-‿involutive _))))) ≈-refl)

graeffe-const : graeffe (const 1#) ≈ₚ const 1#
graeffe-const = ≈-trans (cons-cong (trans (+-cong (trans (+-identityʳ _) (*-identityˡ 1#)) -0#≈0#) (+-identityʳ 1#))
  (≈-refl {[]})) ≈-refl

graeffe-factors : ∀ αs → graeffe (factors αs) ≈ₚ factors (map (λ α → α * α) αs)
graeffe-factors [] = graeffe-const
graeffe-factors (α ∷ αs) = ≈-trans (graeffe-* (linear α) (factors αs))
  (P.*-cong (graeffe-linear α) (graeffe-factors αs))
