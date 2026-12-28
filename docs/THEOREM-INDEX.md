# Theorem index

Authoritative catalogue of exact statements for the modules listed here; each module header gives the statement, proof idea and references, and `*Example` modules give executable checks. All modules use `--safe --without-K`.

## Univariate polynomials over a commutative ring (`Algebra.Polynomial.*`)

Migrated from agda-math (fc4e258) without change of statements; `Ring.IntegerSolver` is replaced by `Polynomial.IntegerSolver` (identical code).

| Module | Summary |
|---|---|
| `Algebra.Polynomial.Base` | Univariate polynomials with coefficient-level equality. |
| `Algebra.Polynomial.Degree` | Degrees of polynomials with coefficient-level equality. |
| `Algebra.Polynomial.Congruence` | Congruences of polynomials, quotient rings A[X]/(f) and the Chinese |
| `Algebra.Polynomial.Euclid` | Division with remainder, greatest common divisors and Bézout |
| `Algebra.Polynomial.Coprime` | Coprime powers of linear factors at unit-separated points. |
| `Algebra.Polynomial.RationalReconstruction` | Rational reconstruction and Padé approximation of polynomials over a |
| `Algebra.Polynomial.DegreeBound` | Strict degree bounds; degrees of divisors and powers over a field. |
| `Algebra.Polynomial.Derivative` | Formal derivative: linearity, product rule, power rule. |
| `Algebra.Polynomial.CoprimeDivisors` | Divisors of coprime polynomials and Euclid's lemma. |
| `Algebra.Polynomial.Wronskian` | W(a, b) = a b′ − a′ b: sums, degree bound, common divisors. |
| `Algebra.Polynomial.MasonStothers` | abc for polynomials over a discrete field, with deg gcd(x, x′) instead of the radical. |
| `Algebra.Polynomial.VanishingDerivative` | Vanishing derivatives and Wronskians; the least P with P·1 = 0. |
| `Algebra.Polynomial.Contraction` | Every P-th coefficient of a polynomial; polynomials in X^P. |
| `Algebra.Polynomial.Fermat` | aⁿ + bⁿ = cⁿ with a, b coprime, n ≥ 3 and n·1 ≠ 0 has only constant solutions. |
| `Algebra.Polynomial.Davenport` | deg f + 2 ≤ 2 deg(f³ − g²) for coprime f, g with 3·1 ≠ 0 and f′ ≠ 0. |
| `Algebra.Polynomial.LinearRecurrence` | Linear recurrences of a finite sequence and Padé approximation. |
| `Algebra.Polynomial.Taylor` | Composition, Taylor expansion at a point and multiplicity by jets. |
| `Algebra.Polynomial.Leibniz` | Coefficients of products and the Leibniz rule for Hasse derivatives. |
| `Algebra.Polynomial.HasseDeriv` | Hasse derivatives H_k g as polynomials (coefficients of g(X+T) in A[X][T]); Leibniz rule, H_0 = id, H_k does not raise the degree bound. |
| `Algebra.Polynomial.HasseTaylor` | `eval (hasse k g) a ≡ coeff (taylor a g) k`; vanishing of H_k g at a for k < m gives (X − a)^m ∣ g. |
| `Algebra.Polynomial.HasseClearing` | f^k · H_k(f^E X^j) = f^E · B with deg B ≤ k·deg f + j for k ≤ E; H_i(f^(i+r)) = f^r · A with deg A ≤ i·deg f. |
| `Algebra.BinomialVanishing` | In a commutative ring, C(n,i)·1 = 0 for 0 < i < n implies (x+y)^n = x^n + y^n. |
| `Algebra.Polynomial.FiniteFieldBinomial` | `binomial-vanishing-roots`: q distinct roots of a^q = a in an integral domain give C(q,i)·1 = 0 for 0 < i < q. |
| `Algebra.Polynomial.HasseFrobenius` | If C(q,i)·1 = 0 for 0 < i < q: H_c(X^(lq)) = 0 for 0 < c < q, and H_k(g X^(lq)) = H_k(g) X^(lq) for k < q. Also `frobenius-poly`: f^q = f(X^q) when a^q = a on A. |
| `Algebra.Polynomial.Roots` | Roots with multiplicity: Σ mᵢ ≤ deg f. |
| `Algebra.Polynomial.MultiplicityBound` | Sum of root multiplicities at unit-separated points, over any commutative |
| `Algebra.Polynomial.JetInterpolation` | Polynomials are determined by enough Hasse jets at distinct points. |

`Ring.FiniteTable` supplies the finite coefficient tables used by the examples.

`Algebra.Polynomial.Base` and `Algebra.Polynomial.Taylor` are the instances at propositional equality of `Polynomial.ListRing` and `Polynomial.ListTaylor`, which hold for any commutative ring with setoid equality.

## Maps out of polynomials

| Module | Summary |
|---|---|
| `Polynomial.Coefficients` | Coefficient lists over a monoid A, their equality and sum. |
| `Algebra.BoundedSum` | A function with S 0 f = ε and S (n+1) f = S n f ∙ f n in a monoid is unique (`unique`). A relation that holds between terms, and is compatible with ε and ∙, holds between sums (`related`); congruence, monotonicity, homomorphic images and closure follow. In a commutative monoid, sums are additive (`∙-homo`) and can be exchanged (`swap`). |
| `Polynomial.Elimination` | For a homomorphism v : A → M into a commutative monoid and an endomorphism T of M, exactly one map satisfies h 0 = 0, h(a + X·p) = v a + T(h p) (`unique`); it is additive (`Homomorphism`) and absorbs homomorphisms (`fusion`). |
| `Polynomial.ListRing` | The commutative ring R[X]. `Substitution`: for a homomorphism φ : R → S into a semiring and x ∈ S commuting with every φ a, the map with h(a + X·p) = φ a + x·h p is a homomorphism of semirings. |
| `Polynomial.ListEval` | Evaluation along a ring homomorphism, an instance of `Substitution`. |
| `Polynomial.ListTaylor` | Composition, an instance of `Substitution`; Taylor expansion and multiplicity by jets. |
| `Polynomial.XqDigits` | Digits in base X^q: P₁(X, X^q) = P₂(X, X^q) with all X-degrees < q implies P₁ = P₂ in R[X][Y] (`digits-unique`); `subst` Y ↦ X^q is a ring homomorphism. |

## Euclidean arithmetic and quadratic orders

Migrated from agda-math (fc4e258). `Ring.QuadraticOrder` contains `Ring.QuadraticExtension` (R[√d]) as t = 0, n = −d and is its replacement here.

| Module | Summary |
|---|---|
| `Algebra.EuclideanGCD` | Extended Euclidean algorithm in any ring with a Euclidean division |
| `Ring.QuadraticOrder` | Quadratic orders R[ω] with ω² = t ω − n |

## Folds over fibres

For a map f of finite sets and values w in a commutative monoid, `push f w j` folds w i over all i with f i = j.

| Module | Summary |
|---|---|
| `Algebra.FibreFold` | Functoriality (`push-id`, `push-∘`), total (`push-total`), dependence on the fibre only (`fibre-cong`), base change along a pullback (`beck-chevalley`). Covers sums and products over fibres. |
| `Algebra.FibreFold.Homomorphism` | Homomorphisms commute with the fold (`natural`), change of variables (`regroup`) |
| `Algebra.WordProduct` | Σ over words v of ∏ᵢ g i (vᵢ) = ∏ᵢ Σₓ g i x (`sum-product`), for any sum over words that satisfies `Algebra.WordSum.IsWordSum` |
| `Algebra.FibreFold.Power` | ∏_j (∏_{f i = j} w i)^(e j) = ∏_i (w i)^(e (f i)) (`regroup-×`) |
| `Algebra.FibreFold.Adjunction` | In an idempotent commutative monoid ordered by x ≤ y ⇔ x = x ∙ y: a ≤ push f w ⇔ a ∘ f ≤ w (`adjunction`), the right Kan extension between ordered sets; the left one in the opposite order |
| `Algebra.FibreFold.Pullback` | Pullback squares of finite sets, and their transpose |
| `Algebra.FinMax` | Maximum of a finite family in ℕ (0 if empty): max f ≤ k ⇔ ∀ i, f i ≤ k (`max-≤`, `max-≤⁻¹`), `≤-max`, properties of all values pass to the maximum (`max-closed`) |
| `Algebra.FinQuantifier` | Boolean `any` and `all` over Fin n with introduction, elimination and congruence. The image of f is ∃ along f of the full set (`image-push`); it is the smallest set containing every f x (`image-least`); image of a composite (`image-∘`) |
| `Algebra.PrimePowerBinomial` | For p prime and k = pᵃ·u with p ∤ u: p^(e ∸ a) ∣ C(pᵉ, k) (`prime-power-divides-choose`), and p ∣ C(pᵉ, k) if k < pᵉ (`prime-divides-choose`) |
