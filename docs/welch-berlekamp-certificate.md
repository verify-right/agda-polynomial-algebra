# An error-locator certificate

Suppose a polynomial `p` is evaluated at several points, but some received
values are wrong. How can one equation accommodate both the correct and the
incorrect values?

For `p(X) = 1 + 2X`, suppose the received value at `X = 1` is 5 instead of 3.
Take the error locator `E(X) = X − 1` and let `Q = pE`. At an uncorrupted
point `x`, the received value `y` equals `p(x)`, so `Q(x) = yE(x)`. At the
corrupted point, `E(1) = 0`, and both sides of the same equation vanish.
[BerlekampWelchExample.agda](../src/Polynomial/BerlekampWelchExample.agda)
checks both cases over the integers.

For a list of error positions, [BerlekampWelch.agda](../src/Polynomial/BerlekampWelch.agda)
constructs `E` as the product of their linear factors and `Q = pE`. The type
of `E` records the number of listed errors, and the type of `Q` records the
sum of that number and the degree bound for `p`. The `certificate` theorem
requires each tested point either to agree with `p` or to occur in the error
list. It then proves `Q(x) = yE(x)` over any commutative ring. The proof reuses
`Polynomial.BatchPolynomials.Aᴾ` and its evaluation laws.

With decidable ring equality, `Construct.errors` filters a received list
against a supplied polynomial `p`; `coverage` proves each claim either
agrees or appears in the filtered list, and `equations` applies the
certificate to every claim. The checked example filters the three received
values `(1, 5, 5)` at points `(0, 1, 2)` to the single error at 1.

This establishes a solution to the locator equations when `p` is known.
[BerlekampWelchUniqueness.agda](../src/Polynomial/BerlekampWelchUniqueness.agda)
proves a complementary uniqueness step. If `Q` has degree at most `d+e`,
`p` at most `d`, and `E` at most `e`, then equations at more than `d+e`
distinct correct positions force every coefficient of `Q−pE` to vanish.
The proof uses the polynomial root bound, decidable zero equality and the
absence of zero divisors. The `received` theorem obtains the required
agreements from the interpolation equations and correctness at those points.
[BerlekampWelchDistance.agda](../src/Polynomial/BerlekampWelchDistance.agda)
filters the correct claims and proves there are more than `d+e` of them when
there are at most `e` errors and more than `d+2e` distinct claims. Its
`Recovery.product-unique` combines this counting argument with the root bound.
The checked four-point example has `d=e=1` and one corrupted value.

[BerlekampWelchRecovery.agda](../src/Polynomial/BerlekampWelchRecovery.agda)
now proves quotient recovery. Given a monic locator `E`, a solution `Q` of
the received equations, and a polynomial `p` within the error bound, its
bounded monic division of `Q` by `E` returns the coefficients of `p` and
zero remainder. The proof combines the distance argument, the dense-to-monic
representation bridge and uniqueness of monic division. It assumes decidable
coefficient equality, no zero divisors and distinct evaluation points. The
[four-point example](../src/Polynomial/BerlekampWelchRecoveryExample.agda)
checks the recovered quotient and remainder.

This does not solve the interpolation equations from the received word.
That step is needed for an executable decoder. For the complete algorithm and its distance
condition, see Stanford CS250, [Lecture 5, §1](https://web.stanford.edu/class/archive/cs/cs250/cs250.1224/lectureNotes/Lecture5-compressed.pdf).

**Exercise.** Change the received value 5 to 9. Why does the equation still
hold at the corrupted point? What happens at a wrong point that is omitted
from the error list?
