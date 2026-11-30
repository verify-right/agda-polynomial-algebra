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

## Provenance

| Module | Source | Change |
|---|---|---|
| `Polynomial.Vector` | Quest 30 `Shared/VectorPolynomial.agda` (`eval`, `eval-cong`) and `Shared/Negacyclic.agda` (`_≈ᵖ_`) | Generalized from commutative rings at level zero to semirings at any level; `eval` written as a fold. |

The Agda standard library has no coefficient-polynomial library. Its Horner normal forms in `Tactic.RingSolver.Core.Polynomial` are internal to the ring solver.
