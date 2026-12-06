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
It does not recover `p` from a received word, solve the equations, or prove
that a solution uniquely recovers `p`. Those
steps are needed for a decoder. For the complete algorithm and its distance
condition, see Stanford CS250, [Lecture 5, §1](https://web.stanford.edu/class/archive/cs/cs250/cs250.1224/lectureNotes/Lecture5-compressed.pdf).

**Exercise.** Change the received value 5 to 9. Why does the equation still
hold at the corrupted point? What happens at a wrong point that is omitted
from the error list?
