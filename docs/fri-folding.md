# Splitting a polynomial for FRI folding

How can one replace a polynomial by one with half as many coefficients?
Start with

```text
p(X) = 1 + 2X + 3X² + 4X³
     = (1 + 3X²) + X(2 + 4X²).
```

Writing `Y = X²` gives the even part `E(Y) = 1 + 3Y` and the odd part
`O(Y) = 2 + 4Y`. For a challenge `α`, the folded polynomial is
`E(Y) + α O(Y)`. With `α = 5`, its coefficients are `11, 23`; evaluating
at `Y = 4` gives `103`. [Polynomial.Examples](../src/Polynomial/Examples.agda)
checks the coefficients and evaluation by computation.

[Polynomial.ParitySplit](../src/Polynomial/ParitySplit.agda) represents a
polynomial by a coefficient vector of length `2n`. Its `even` and `odd`
functions each return `n` coefficients. `interleave-split`,
`even-interleave`, and `odd-interleave` prove that splitting and interleaving
are inverse operations on these vectors. Trailing zero coefficients are kept,
so the result is an equality of coefficient vectors, not just an equality of
polynomial functions.

Over any semiring, `eval-split` proves

```text
p(x) = E(x²) + x O(x²).
```

The proof groups adjacent coefficients and applies the same identity to the
remaining vector. [Polynomial.FRIFold](../src/Polynomial/FRIFold.agda) reuses
`Polynomial.Twisted.eval-fold` over a commutative ring to prove

```text
eval (fold α p) y = E(y) + α O(y).
```

This gives the coefficient-level algebra for a binary fold. Recovering a fold
from evaluations at `x` and `−x` additionally needs appropriate inverses; the
current theorems do not provide that recovery, an interactive protocol, or a
soundness bound. See Haböck, [*A summary on the FRI low degree test*, §3.1](https://eprint.iacr.org/2022/1216).

**Exercise.** Split `p(X) = 2 + X + 4X² + 3X³`, then compute its fold at
`α = 2`. Check the result at `Y = 3` in both forms.

For arity `a`, [Polynomial.ResidueSplit](../src/Polynomial/ResidueSplit.agda)
separates a vector of `k·a` coefficients into `a` vectors of length `k`.
The part at index `j` contains coefficients with exponents `i·a + j`.
`merge-split` and `split-merge` prove both inverse laws for any coefficient
type, including zero-sized vectors. The example in `Polynomial.Examples`
splits `0, 1, 2, 3, 4, 5` into `(0, 3)`, `(1, 4)`, and `(2, 5)`.
The inverse-DFT interpolation identity remains separate.

`Polynomial.BlockEvaluation.eval-blocks` evaluates consecutive blocks with
Horner's rule at `x^a`, after evaluating each block at `x`.
`Polynomial.ResidueEvaluation.eval-split-blocks` applies that identity to the
blocks reconstructed from residue classes. Both results hold over any
semiring. `Polynomial.ResidueInterchange.eval-residues` interchanges the two evaluation
orders over a commutative semiring. It proves `p(x) = Σⱼ xʲ Fⱼ(xᵃ)` in
Horner form, where `Fⱼ` is residue part `j`.

`Polynomial.ResidueFold.fold` combines the residue parts at a challenge `α`.
`eval-fold` proves that evaluating the result at `y` is the same as evaluating
each part at `y` and combining those values at `α`. In particular, `self-fold`
recovers `p(x)` by choosing `α = x` and `y = x^a`. For the modulo-three vector
above and `α = 2`, the folded coefficients are `(10, 31)`, as checked in
`Polynomial.Examples`. This coefficient identity does not recover the parts
from oracle evaluations at roots of unity.
