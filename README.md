# Polynomial algebra in Agda

Constructive univariate polynomial algebra over the commutative rings of the Agda standard library.

A polynomial of degree below `n` is its coefficient vector `Vec Carrier n`, lowest degree first. Trailing zeros are kept, so `_≈ᵖ_` compares coefficients, not polynomial functions.

## Evaluation

[Vector.agda](src/Polynomial/Vector.agda), over any semiring.

| Agda | Mathematical content |
|---|---|
| `eval : ∀ {n} → Vec Carrier n → Carrier → Carrier` | [Horner's method](https://en.wikipedia.org/wiki/Horner%27s_method) $a_0+x(a_1+x(\cdots))$, defined as `foldr′` of the vector. |
| `eval-cong : ∀ {n} (as bs : Vec Carrier n) → as ≈ᵖ bs → ∀ x → eval as x ≈ eval bs x` | Equal coefficients give equal values. |

`as ≈ᵖ bs` is `∀ i → lookup as i ≈ lookup bs i`. The standard library's inductive `Data.Vec.Relation.Binary.Pointwise.Inductive.Pointwise` is equivalent by `Pointwise-lookup`.

## Synthetic division

[Division.agda](src/Polynomial/Division.agda), over any commutative ring. No inverses are used.

| Agda | Mathematical content |
|---|---|
| `slopes : ∀ {n} → Vec Carrier n → Carrier → Vec Carrier n` | [Synthetic division](https://en.wikipedia.org/wiki/Synthetic_division) by $X-r$: the quotient coefficients are the partial Horner values at $r$. |
| `division : ∀ {n} (p : Vec Carrier (suc n)) r x → eval p x ≈ eval p r + (x - r) * eval (slopes (tail p) r) x` | [Polynomial remainder theorem](https://en.wikipedia.org/wiki/Polynomial_remainder_theorem) $p(x)=p(r)+(x-r)\,q(x)$. |

Mathlib states the remainder theorem for monic division in [Div.lean] as `Polynomial.mul_divByMonic_eq_iff_isRoot`.

## Provenance

| Module | Source | Change |
|---|---|---|
| `Polynomial.Vector` | Quest 30 `Shared/VectorPolynomial.agda` (`eval`, `eval-cong`) and `Shared/Negacyclic.agda` (`_≈ᵖ_`) | Generalized from commutative rings at level zero to semirings at any level; `eval` written as a fold. |
| `Polynomial.Division` | The `division` lemma of Quest 30 `PolynomialCRT/Newton.agda` | Quest 30 converted vectors to the dense `Poly` type of `DensePolynomial.agda` to reuse `DensePolynomialLaws.division`. The same two ring identities (`division-base`, `division-step`) are now proved on vectors, which removes the conversions `dense`, `dense-eval` and `quotient-eval`. |

The Agda standard library has no coefficient-polynomial library. Its Horner normal forms in `Tactic.RingSolver.Core.Polynomial` are internal to the ring solver.

`DensePolynomial.agda` and `DensePolynomialLaws.agda` occur unchanged in Quest 15, Quest 28 and Quest 30, and as `Ring.DensePolynomial*` in agda-sumcheck. `Poly n` there is isomorphic to `Vec Carrier (suc n)`.

[Div.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Div.lean
