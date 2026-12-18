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
| `Algebra.Polynomial.LinearRecurrence` | Linear recurrences of a finite sequence and Padé approximation. |
| `Algebra.Polynomial.Taylor` | Composition, Taylor expansion at a point and multiplicity by jets. |
| `Algebra.Polynomial.Leibniz` | Coefficients of products and the Leibniz rule for Hasse derivatives. |
| `Algebra.Polynomial.Roots` | Roots with multiplicity: Σ mᵢ ≤ deg f. |
| `Algebra.Polynomial.MultiplicityBound` | Sum of root multiplicities at unit-separated points, over any commutative |
| `Algebra.Polynomial.JetInterpolation` | Polynomials are determined by enough Hasse jets at distinct points. |

`Ring.FiniteTable` supplies the finite coefficient tables used by the examples.

## Euclidean arithmetic and quadratic orders

Migrated from agda-math (fc4e258). `Ring.QuadraticOrder` contains `Ring.QuadraticExtension` (R[√d]) as t = 0, n = −d and is its replacement here.

| Module | Summary |
|---|---|
| `Algebra.EuclideanGCD` | Extended Euclidean algorithm in any ring with a Euclidean division |
| `Ring.QuadraticOrder` | Quadratic orders R[ω] with ω² = t ω − n |
