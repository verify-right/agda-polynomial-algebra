# Decisions

**Coefficient vectors.** Polynomials are `Vec Carrier n`. The earlier dense type `Poly n` (a constant or a coefficient followed by `Poly n`) is isomorphic to `Vec Carrier (suc n)`, but cannot represent the empty polynomial and needs its own `lookup`, folds and conversions. With vectors, evaluation is the standard-library fold and the remainder theorem is proved without conversion.

**Degree bounds, not degrees.** The length is an upper bound. Trailing zeros are kept, so no decidable equality on the ring is needed and all operations compute in any commutative ring.

**Inverses as data.** Interpolation takes `Units`, an inverse for each difference of nodes, instead of assuming a field. Over a field with decidable equality, `Units` can be computed from distinctness. Over other rings, such as `ℤ/n` or polynomial quotients, the requirement is exactly what the proof uses.

**Coefficientwise equality by lookup.** `_≈ᵖ_` is `∀ i → lookup as i ≈ lookup bs i`, the form of the ported proofs. It is equivalent to the standard library's inductive pointwise relation by `Pointwise-lookup`.
