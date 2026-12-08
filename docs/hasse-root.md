# A first-order Hasse condition

The zeroth Hasse derivative of `p` is `p`. For a polynomial over a
commutative ring, synthetic division gives

\[
  p(x)=p(r)+(x-r)q(x).
\]

`Polynomial.HasseRoot.root-factor` uses the existing synthetic quotient to
show that `p(r) = 0` exactly when `p(x) = (x-r)q(x)` for every `x`. The
`factor-zero` also accepts an arbitrary quotient length. The
result is stated as equality of evaluations; it does not assert coefficient
equality from equality of functions over a finite ring. Higher multiplicities
and the Hasse product rule need additional lemmas.

The derivative convention and Taylor formula are described in
[Hasse derivatives](https://encyclopediaofmath.org/wiki/Hasse_derivative).
