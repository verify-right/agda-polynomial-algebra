# Newton interpolation over a commutative ring

Let `R` be a commutative ring. A polynomial with coefficients $a_0,\dots,a_{n-1}$ is stored as the vector `a₀ ∷ … ∷ aₙ₋₁ ∷ []`, and

$$
p(x)=a_0+x\bigl(a_1+x(a_2+\cdots)\bigr)
$$

is evaluated by Horner's rule (`eval`).

## Division by $X-r$

Write $p=a+X\,p'$, where $p'$ has the remaining coefficients. Its value at $r$ is $a+r\,p'(r)$. Synthetic division divides by $X-r$ without inverses:

$$
p(x)=p(r)+(x-r)\,q(x),
$$

where the coefficients of $q$ are the partial Horner values $p'(r), p''(r),\dots$ (`slopes`). The proof (`division`) is induction on the coefficients and needs only the ring laws together with $x=r+(x-r)$.

## Divided differences

Given nodes $r_0,\dots,r_{n-1}$ and values $y_0,\dots,y_{n-1}$, Newton's method looks for

$$
p(X)=y_0+(X-r_0)\,q(X),
$$

which already gives $p(r_0)=y_0$. At another node $r_j$ the requirement $p(r_j)=y_j$ becomes

$$
q(r_j)=\frac{y_j-y_0}{r_j-r_0}.
$$

These are the first divided differences. The function $q$ is found by the same method on the remaining $n-1$ nodes. `interpolate` performs this recursion, and `join r y q` converts $y+(X-r)q$ back to ordinary coefficients.

Only the denominators $r_j-r_k$ with $k<j$ must be invertible. `Units rs` holds one inverse for each such pair. In a field this means the nodes are distinct. In `ℤ/15`, for instance, the nodes `0, 1, 2` qualify while `0, 3` do not.

## Both directions

* `at-nodes`: the interpolant has the given value at every node.
* `recover`: if the values come from a polynomial $p$ with $n$ coefficients, interpolation returns exactly the coefficients of $p$. The proof divides $p$ by $X-r_0$ and compares the quotient with the recursive interpolant.

So evaluation at the nodes is a bijection between coefficient vectors and value tables; its matrix is the Vandermonde matrix $(r_i^{\,j})$. No determinant is computed.

## Example

`Polynomial.Examples` takes $p=1+2X+3X^2$ over the rationals, nodes $0,1,2$ and values $1,6,17$. The inverses of $1-0$, $2-0$ and $2-1$ are $1$, $1/2$ and $1$. Agda evaluates `interpolate` to `1 ∷ 2 ∷ 3 ∷ []` and checks the equation by `refl`.

## References

* D. E. Knuth, *The Art of Computer Programming*, vol. 2, §4.6.4 (Horner's rule and interpolation).
* [Newton polynomial](https://en.wikipedia.org/wiki/Newton_polynomial), [synthetic division](https://en.wikipedia.org/wiki/Synthetic_division).
