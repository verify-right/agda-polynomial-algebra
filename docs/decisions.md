# Decisions

**Coefficient vectors.** Polynomials are `Vec Carrier n`. The earlier dense type `Poly n` (a constant or a coefficient followed by `Poly n`) is isomorphic to `Vec Carrier (suc n)`, but cannot represent the empty polynomial and needs its own `lookup`, folds and conversions. With vectors, evaluation is the standard-library fold and the remainder theorem is proved without conversion.

**Degree bounds, not degrees.** The length is an upper bound. Trailing zeros are kept, so no decidable equality on the ring is needed and all operations compute in any commutative ring.

**Inverses as data.** Interpolation takes `Units`, an inverse for each difference of nodes, instead of assuming a field. Over a field with decidable equality, `Units` can be computed from distinctness. Over other rings, such as `ℤ/n` or polynomial quotients, the requirement is exactly what the proof uses.

**Coefficientwise equality by lookup.** `_≈ᵖ_` is `∀ i → lookup as i ≈ lookup bs i`, the form of the ported proofs. It is equivalent to the standard library's inductive pointwise relation by `Pointwise-lookup`.

**Universe levels.** All modules take rings at arbitrary levels. `Units` therefore lives in `Set (c ⊔ ℓ)`, and its empty case is the polymorphic unit: clients at level zero write `lift tt` (or `tt` from `Data.Unit.Polymorphic.Base`) where the Quest 30 sources wrote `tt`.

**Cubical compatibility.** Modules are checked with `--cubical-compatible`, the standard library's setting, so that they can be imported from both `--without-K` and cubical-compatible developments. As in the standard library, the warning about indexed matches that do not compute on transports is disabled in the library file.

**Coefficient normal forms.** `Negacyclic`, `Projection` and `CRT` take `nf` with `nf-correct : ∀ x → nf x ≈ x`. Computation over ℕ representatives of `ℤ/q` then stays reduced, which keeps closed examples with large moduli checkable by `refl`. The identity is the specification instance. The archived sources passed the same parameter to `VectorPolynomial`; evaluation does not need it, so `Polynomial.Vector` omits it.

**Products modulo X^n − t.** `Polynomial.Twisted` multiplies in `R[X]/(X^n−t)` for any `t`; the truncated ring (`t = 0`) and the cyclic group algebra (`t = 1`) are instances. `Polynomial.Negacyclic` keeps its own `mul`, with coefficient `c_i + (−c_{i+n})`, because downstream proofs (ML-KEM, ML-DSA, the matrices of agda-math) use that shape; its evaluation theorems are derived from the twisted ones through `reduce-fold`. The ordinary product is exposed only as the coefficient family `convolution`; a product of polynomial rings with variable length is not yet defined.

**Sums over Fin.** Convolution sums are the standard library's `Algebra.Definitions.RawMonoid.sum`, the same as agda-finite-fourier's `Algebra.FiniteSums`.

**Laws from computation rules.** `Polynomial.Elimination` proves its laws for every function that satisfies the two computation rules, not only for `fold`. Existing definitions such as `eval` and `_*ₚ_` keep their form and their closed terms compute as before; each supplies the rules by `refl` and obtains congruence, additivity and uniqueness. `Substitution` takes any semiring and requires x to commute with the image of φ, so that evaluation at a matrix is included.
