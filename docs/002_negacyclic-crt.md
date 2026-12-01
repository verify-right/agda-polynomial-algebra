# Negacyclic multiplication and the Chinese remainder theorem

Ring-LWE cryptography and FHE schemes such as BGV, BFV and CKKS compute in $R[X]/(X^n+1)$. This tutorial explains how the library multiplies there and why the product can be computed through residues.

## Reduction by $X^n=-1$

A polynomial of degree below $n$ is a vector of $n$ coefficients. The ordinary product of two such vectors has degree below $2n-1$. Write its coefficients as $c_0,\dots,c_{2n-2}$ and split them into a low half $c_0,\dots,c_{n-1}$ and a high half $c_n,\dots,c_{2n-1}$, with $c_{2n-1}=0$. In $R[X]/(X^n+1)$ we have $X^{n+i}=-X^i$, so coefficient $i$ of the product is

$$
c_i-c_{i+n}.
$$

This is `coefficient`; `mul` tabulates it. For example, in $\mathbb{Z}[X]/(X^4+1)$,

$$
(1+X^3)(1+2X)=1+2X+X^3+2X^4=-1+2X+X^3 .
$$

`Polynomial.Examples.NegacyclicExample.product` checks this by `refl`.

The coefficients may be stored in a non-canonical form, for instance natural numbers representing residues modulo $q$. The module parameter `nf` reduces each computed coefficient to a normal form, and `nf-correct` states that it is the same ring element. Taking `nf` to be the identity gives the specification.

## Evaluation at a root of $X^n+1$

Let $z$ satisfy $z^n=-1$. Evaluating the ordinary product $c$ gives

$$
c(z)=\text{low}(z)+z^n\,\text{high}(z)=\text{low}(z)-\text{high}(z),
$$

which is the value of the reduced product. Since evaluation of the ordinary product is multiplicative (`convolution-eval`), so is evaluation of the negacyclic one:

$$
(a\cdot b)(z)=a(z)\,b(z)\qquad(\texttt{negacyclic-mul-eval}).
$$

`Polynomial.Projection` adds a change of coefficients. If $\varphi:R\to S$ preserves $+$, $-$, $0$ and $\times$ and $z\in S$ satisfies $z^n=-1$, then $a\mapsto (\varphi a)(z)$ is multiplicative (`project-product`). This covers reduction modulo a divisor $q'\mid q$ (an RNS limb) and maps into an extension ring, such as the quadratic factors of ML-KEM.

## Recovering the product

Suppose $z_0,\dots,z_{n-1}$ are roots of $X^n+1$ whose differences $z_j-z_k$ are invertible. Then

$$
a\;\mapsto\;(a(z_0),\dots,a(z_{n-1}))
$$

is a ring isomorphism $R[X]/(X^n+1)\cong R^n$, the Chinese remainder theorem for the factorization $X^n+1=\prod_i (X-z_i)$. The library proves the two halves separately:

* multiplicativity of each coordinate (`Factor.At.product`), from the section above;
* bijectivity, by Newton interpolation (`Split.reconstruct` and `Split.realize`, from `recover` and `at-nodes`).

`Split.multiply` multiplies the $n$ values pointwise and interpolates. `Split.correct` states that the result has the same coefficients as `mul`. The number-theoretic transform is a fast way to evaluate at these nodes; the theorem does not depend on how the evaluation is computed.

`Decode` is the general form. It accepts residues in any rings $S_i$ and a scalar observation `read i` of each residue, provided the observation is the value of some coefficient row at node $i$. ML-KEM uses it with quadratic residues and two rows; agda-fhe uses `Split` with residues modulo two primes.

## References

* V. Lyubashevsky, C. Peikert and O. Regev, [On Ideal Lattices and Learning with Errors over Rings](https://doi.org/10.1145/2535925), J. ACM 60(6), 2013. Section 2 introduces $\mathbb{Z}_q[X]/(X^n+1)$ and its CRT basis.
* [Chinese remainder theorem for rings](https://en.wikipedia.org/wiki/Chinese_remainder_theorem#Over_univariate_polynomial_rings_and_Euclidean_domains).
* Mathlib: [`Polynomial.eval_mul`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Eval/Defs.html) (multiplicativity of evaluation) and [`Ideal.quotientInfRingEquivPiQuotient`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Ideal/Quotient/Operations.html) (CRT for pairwise coprime ideals).
