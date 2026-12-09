# Polynomial algebra in Agda

[Tutorials](TUTORIALS.md)

Constructive univariate polynomial algebra over the commutative rings of the Agda standard library.

## Status

Up to date, AI created research progress is on [develop](../../tree/develop) branch. [AI friendly summary](../../tree/develop/README.md).
Human review version is on [main](../../tree/main). It takes time :)

Results are mined from large AI generated proofs (including FLT, GRH, 

# AI consumable summary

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

## Newton interpolation

[Newton.agda](src/Polynomial/Newton.agda), over any commutative ring. The only inverses are those of the differences between nodes, and they are supplied as data.

| Agda | Mathematical content |
|---|---|
| `Units : ∀ {n} → Vec Carrier n → Set (c ⊔ ℓ)` | For each node $r_k$, an inverse of $r_j-r_k$ for every later node $r_j$. |
| `interpolate : ∀ {n} (rs : Vec Carrier n) → Units rs → (Fin n → Carrier) → Vec Carrier n` | [Newton's divided differences](https://en.wikipedia.org/wiki/Newton_polynomial), returned as ordinary coefficients. |
| `eval-join : ∀ {n} r y (q : Vec Carrier n) x → eval (join r y q) x ≈ y + (x - r) * eval q x` | `join r y q` computes the coefficients of $y+(X-r)\,q$. |
| `at-nodes : ∀ {n} (rs : Vec Carrier n) (units : Units rs) y (i : Fin n) → eval (interpolate rs units y) (lookup rs i) ≈ y i` | The interpolant takes the prescribed values. |
| `recover : ∀ {n} (rs : Vec Carrier n) (units : Units rs) y (p : Vec Carrier n) → (∀ i → y i ≈ eval p (lookup rs i)) → interpolate rs units y ≈ᵖ p` | Uniqueness: $n$ values at the nodes determine all $n$ coefficients. |

Together, `at-nodes` and `recover` say that evaluation at the nodes and `interpolate` are mutually inverse; their matrix is the [Vandermonde matrix](https://en.wikipedia.org/wiki/Vandermonde_matrix).

[Examples.agda](src/Polynomial/Examples.agda) interpolates $1+2X+3X^2$ from its values at $0,1,2$ over the rationals of the standard library. The coefficients are checked by `refl`.

Mathlib's [Lagrange.lean] constructs the Lagrange form over a field (`Lagrange.interpolate`, `eval_interpolate_at_node`) and proves uniqueness from a degree bound (`eq_of_degree_sub_lt_of_eval_finset_eq`). agda-sumcheck's `Ring.LagrangeInverse` gives the Lagrange form over a commutative ring with certified barycentric weights.

## Provenance

| Module | Source | Change |
|---|---|---|
| `Polynomial.Vector` | Quest 30 `Shared/VectorPolynomial.agda` (`eval`, `eval-cong`) and `Shared/Negacyclic.agda` (`_≈ᵖ_`) | Generalized from commutative rings at level zero to semirings at any level; `eval` written as a fold. |
| `Polynomial.Division` | The `division` lemma of Quest 30 `PolynomialCRT/Newton.agda` | Quest 30 converted vectors to the dense `Poly` type of `DensePolynomial.agda` to reuse `DensePolynomialLaws.division`. The same two ring identities (`division-base`, `division-step`) are now proved on vectors, which removes the conversions `dense`, `dense-eval` and `quotient-eval`. |
| `Polynomial.Newton` | Quest 30 `PolynomialCRT/Newton.agda` | Same definitions and theorem statements, generalized to any universe levels. |

The Agda standard library has no coefficient-polynomial library. Its Horner normal forms in `Tactic.RingSolver.Core.Polynomial` are internal to the ring solver.

`DensePolynomial.agda` and `DensePolynomialLaws.agda` occur unchanged in Quest 15, Quest 28 and Quest 30, and as `Ring.DensePolynomial*` in agda-sumcheck. `Poly n` there is isomorphic to `Vec Carrier (suc n)`.

[Lagrange.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Lagrange.lean
[Div.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Div.lean
