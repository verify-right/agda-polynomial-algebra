# Polynomial algebra in Agda

[Tutorials](TUTORIALS.md) · [Decisions](docs/decisions.md)

Constructive univariate polynomial algebra over the commutative rings of the Agda standard library.

A polynomial of degree below `n` is its coefficient vector `Vec Carrier n`, lowest degree first. Trailing zeros are kept, so `_≈ᵖ_` compares coefficients, not polynomial functions.

## Evaluation

[Vector.agda](src/Polynomial/Vector.agda), over any semiring.

| Agda | Mathematical content |
|---|---|
| `eval : ∀ {n} → Vec Carrier n → Carrier → Carrier` | [Horner's method](https://en.wikipedia.org/wiki/Horner%27s_method) $a_0+x(a_1+x(\cdots))$, defined as `foldr′` of the vector. |
| `eval-cong : ∀ {n} (as bs : Vec Carrier n) → as ≈ᵖ bs → ∀ x → eval as x ≈ eval bs x` | Equal coefficients give equal values. |

| `eval-append : ∀ {m n} (as : Vec Carrier m) (bs : Vec Carrier n) x → eval (as ++ bs) x ≈ eval as x + (x ^ m) * eval bs x` | Appending $b$ to $a$ gives $a+X^m b$. `_^_` is the standard library's `Algebra.Definitions.RawSemiring._^_`. |

`as ≈ᵖ bs` is `∀ i → lookup as i ≈ lookup bs i`. The standard library's inductive `Data.Vec.Relation.Binary.Pointwise.Inductive.Pointwise` is equivalent by `Pointwise-lookup`.

## Synthetic division

[Division.agda](src/Polynomial/Division.agda), over any commutative ring. No inverses are used.

| Agda | Mathematical content |
|---|---|
| `slopes : ∀ {n} → Vec Carrier n → Carrier → Vec Carrier n` | [Synthetic division](https://en.wikipedia.org/wiki/Synthetic_division) by $X-r$: the quotient coefficients are the partial Horner values at $r$. |
| `division : ∀ {n} (p : Vec Carrier (suc n)) r x → eval p x ≈ eval p r + (x - r) * eval (slopes (tail p) r) x` | [Polynomial remainder theorem](https://en.wikipedia.org/wiki/Polynomial_remainder_theorem) $p(x)=p(r)+(x-r)\,q(x)$. |

Mathlib states the remainder theorem for monic division in [Div.lean] as `Polynomial.mul_divByMonic_eq_iff_isRoot`.

## Newton interpolation

[Newton.agda](src/Polynomial/Newton.agda), over any commutative ring. The only inverses are those of the differences between nodes, and they are supplied as data.

| Agda | Mathematical content |
|---|---|
| `Units : ∀ {n} → Vec Carrier n → Set (c ⊔ ℓ)` | For each node $r_k$, an inverse of $r_j-r_k$ for every later node $r_j$. |
| `interpolate : ∀ {n} (rs : Vec Carrier n) → Units rs → (Fin n → Carrier) → Vec Carrier n` | [Newton's divided differences](https://en.wikipedia.org/wiki/Newton_polynomial), returned as ordinary coefficients. |
| `eval-join : ∀ {n} r y (q : Vec Carrier n) x → eval (join r y q) x ≈ y + (x - r) * eval q x` | `join r y q` computes the coefficients of $y+(X-r)\,q$. |
| `at-nodes : ∀ {n} (rs : Vec Carrier n) (units : Units rs) y (i : Fin n) → eval (interpolate rs units y) (lookup rs i) ≈ y i` | The interpolant takes the prescribed values. |
| `recover : ∀ {n} (rs : Vec Carrier n) (units : Units rs) y (p : Vec Carrier n) → (∀ i → y i ≈ eval p (lookup rs i)) → interpolate rs units y ≈ᵖ p` | Uniqueness: $n$ values at the nodes determine all $n$ coefficients. |

Together, `at-nodes` and `recover` say that evaluation at the nodes and `interpolate` are mutually inverse; their matrix is the [Vandermonde matrix](https://en.wikipedia.org/wiki/Vandermonde_matrix).

[Examples.agda](src/Polynomial/Examples.agda) interpolates $1+2X+3X^2$ from its values at $0,1,2$ over the rationals of the standard library. The coefficients are checked by `refl`.

Mathlib's [Lagrange.lean] constructs the Lagrange form over a field (`Lagrange.interpolate`, `eval_interpolate_at_node`) and proves uniqueness from a degree bound (`eq_of_degree_sub_lt_of_eval_finset_eq`). agda-sumcheck's `Ring.LagrangeInverse` gives the Lagrange form over a commutative ring with certified barycentric weights.

## Products

[Convolution.agda](src/Polynomial/Convolution.agda) and [Negacyclic.agda](src/Polynomial/Negacyclic.agda), over any commutative ring. `Negacyclic` takes a normal form `nf` for coefficients with `nf-correct : ∀ x → nf x ≈ x`; the identity is always valid. [Tutorial](docs/002_negacyclic-crt.md).

| Agda | Mathematical content |
|---|---|
| `convolution : ∀ {m n} → Vec Carrier m → Vec Carrier n → ℕ → Carrier` | Coefficient $k$ of the ordinary product, $\sum_{i+j=k} a_i b_j$. |
| `convolution-eval : ∀ {m n} (as : Vec Carrier m) (bs : Vec Carrier n) x → prefix (n +ℕ m) (convolution as bs) x ≈ eval as x * eval bs x` | Evaluation is multiplicative. |
| `full-convolution-eval : ∀ {n} (a b : Vec Carrier n) x → eval (low a b ++ high a b) x ≈ eval a x * eval b x` | The low and high halves of the ordinary product, joined, evaluate to the product. |
| `Twisted.mul : ∀ {n} → Carrier → Vec Carrier n → Vec Carrier n → Vec Carrier n` | [Twisted.agda](src/Polynomial/Twisted.agda): multiplication in $R[X]/(X^n-t)$, coefficient $i$ is $c_i+t\,c_{i+n}$. $t=-1$ is the negacyclic ring, $t=1$ the group algebra of the cyclic group, $t=0$ the truncated ring $R[X]/(X^n)$. |
| `Twisted.twisted-mul-eval : ∀ {n} t (a b : Vec Carrier n) x → x ^ n ≈ t → eval (Twisted.mul t a b) x ≈ eval a x * eval b x` | Evaluation at a root of $X^n-t$ is multiplicative; `Twisted.eval-twisted` is the folding step. |
| `mul : ∀ {n} → Poly n → Poly n → Poly n` | Multiplication in $R[X]/(X^n+1)$: coefficient $i$ is $c_i-c_{i+n}$. |
| `reduce-fold`, `eval-negacyclic`, `negacyclic-mul-eval : ∀ {n} (a b : Poly n) x → x ^ n ≈ - 1# → eval (mul a b) x ≈ eval a x * eval b x` | `reduce` is `Twisted.fold` at $t=-1$, so the negacyclic evaluation theorems are instances of the twisted ones. |
| `add-assoc`, `add-comm`, `add-identity`, `add-inverse`, `scale-add`, `scale-assoc`, `scale-one` | Coefficientwise module laws. |

[NegacyclicLaws.agda](src/Polynomial/NegacyclicLaws.agda):

| Agda | Mathematical content |
|---|---|
| `mul-add-left`, `mul-add-right` | $(a+b)c = ac+bc$ and $a(b+c) = ab+ac$ in $R[X]/(X^n+1)$. |
| `mul-scale-right : ∀ {n} s (a b : Poly n) → mul a (scale s b) ≈ᵖ scale s (mul a b)` | Multiplication commutes with scalars. |
| `mul-cong`, `mul-normalize` | Multiplication respects coefficientwise equality, so normalizing the factors first does not change the product. |
| `convolution-add-left`, `convolution-add-right`, `convolution-scale-right`, `convolution-cong` | The same laws for the ordinary product. |

## Change of coefficients

[Projection.agda](src/Polynomial/Projection.agda), for commutative rings `R`, `S` and `φ : Carrier R → Carrier S` with `IsRingWithoutOneHomomorphism`.

| Agda | Mathematical content |
|---|---|
| `map-mul : ∀ {n} (a b : P.Poly n) → V.map φ (P.mul a b) T.≈ᵖ T.mul (V.map φ a) (V.map φ b)` | $\varphi$ applied to coefficients is a homomorphism $R[X]/(X^n+1)\to S[X]/(X^n+1)$ for products. |
| `project-product : ∀ {n} (a b : P.Poly n) x → x T.^ n ≈ - 1# → project (P.mul a b) x ≈ project a x * project b x` | $a\mapsto(\varphi a)(z)$ is multiplicative when $z^n=-1$. |
| `low-map`, `high-map`, `split-map-eval` | The halves of the ordinary product commute with $\varphi$; evaluating the mapped halves gives the product of the mapped factors at any $x$, root or not. |

## Multiplication by X and cyclic vectors

[Shift.agda](src/Polynomial/Shift.agda), over a commutative semiring with a coefficient normal form; [Push.agda](src/Polynomial/Push.agda) holds the underlying vector operations.

| Agda | Mathematical content |
|---|---|
| `shift : ∀ {n} → Carrier → Vec Carrier n → Vec Carrier n` | Multiplication by $X$ in $R[X]/(X^n-t)$: $(a_0,\dots,a_{n-1})\mapsto(t\,a_{n-1},a_0,\dots,a_{n-2})$. |
| `Represent.φ` | For an endomorphism $T$ of a left semimodule $M$ (the standard library's `IsLeftSemimoduleHomomorphism`) and $e\in M$: $\varphi(a)=\sum_i a_i T^i e$, computed in Horner form $a_0e+T(a_1e+T(\cdots))$. |
| `Represent.represent : ∀ {n} t (a : Vec Carrier n) → T^[ n ] e ≈ᴹ t *ₗ e → φ (shift t a) ≈ᴹ T (φ a)` | If $T^ne=te$, then $\varphi$ intertwines multiplication by $X$ with $T$. `represent-pow` iterates it. |
| `Evaluation.eval-shift : ∀ {n} t (a : Vec Carrier n) → x ^ n ≈ t → eval (shift t a) x ≈ x * eval a x` | The instance $M=R$, $T=(x\,\cdot)$, $e=1$, where $\varphi$ is `eval` (`φ-eval`). |

With $t=0$ and $\varphi$ bijective, $(M,T)$ is isomorphic to $(R[X]/(X^n),X)$: this is the block of Lean's [`IsBlock`][Blocks.lean], a nilpotent operator with a cyclic vector whose annihilator is $(X^n)$.

[Truncated.agda](src/Polynomial/Truncated.agda), over any semiring. `T = push 0#` is multiplication by $X$ in $R[X]/(X^n)$, and `Low k a` says $a_0=\dots=a_{k-1}=0$, that is $a\in X^kR[X]/(X^n)$.

| Agda | Mathematical content |
|---|---|
| `nilpotent : ∀ {n} (a : Vec Carrier n) → Zero (iterate T n a)` | $T^n=0$. |
| `range-low`, `low-range` | $\operatorname{range}T^k=$ `Low k`; `low-range` computes the preimage with `pull`, which shifts towards degree 0. |
| `low-kernel : ∀ {n} m k (a : Vec Carrier n) → n ≤ m + k → Low k a → Zero (iterate T m a)` | `Low k` $\subseteq\ker T^m$ when $n\le m+k$. |
| `kernel-low : ∀ {n} m k (a : Vec Carrier n) → m + k ≤ n → Zero (iterate T m a) → Low k a` | $\ker T^m\subseteq$ `Low k` when $m+k\le n$. |

Together, for $k+m=n$: $\operatorname{range}T^k=\ker T^{m}$, the fact "ran $t^k$ equals ker $t^{d-k}$" of §2 of [the paper][isp]. For a block, $\varphi$ transports these statements; the transport is not formalized here. The Lean development does not state the identity and uses its consequence [`IsBlock.reach`][Blocks.lean].

[OperatorExamples.agda](src/Polynomial/OperatorExamples.agda) checks by `refl` over $\mathbb Z$: $(1+X)(1+X^2)$ modulo $X^3-1$, $X^3+1$ and $X^3$; multiplication by $X$ as a rotation and as a shift; $T^3=0$; the preimage of $5X^2$ under $X^2$; and the telescoping identity for $3^3\cdot2-2\cdot5^3=-196$.

## Intertwining

[Intertwining.agda](src/Polynomial/Intertwining.agda), for semirings $R$, $S$ and an $(R,S)$-bisemimodule $M$ (the standard library's `Algebra.Module.Bundles.Bisemimodule`). The rings need not be commutative. The typical instance is $R=\operatorname{End}(E)$, $S=\operatorname{End}(F)$, $M=\operatorname{Hom}(F,E)$; the regular bimodule `Algebra.Module.Construct.TensorUnit.bisemimodule` gives commutation in one ring.

| Agda | Mathematical content |
|---|---|
| `Intertwines a w b` | $a\cdot w\approx w\cdot b$. |
| `zero-intertwines`, `one-intertwines`, `+-intertwines`, `*-intertwines` | The pairs $(a,b)$ intertwined by $w$ form a subsemiring of $R\times S$. |
| `eval-intertwines : ∀ {n} (as : Vec R.Carrier n) (bs : Vec S.Carrier n) {a w b} → Coefficients as w bs → Intertwines a w b → Intertwines (A.eval as a) w (B.eval bs b)` | If $a_i w = w b_i$ for all coefficients and $aw=wb$, then $p(a)\,w = w\,q(b)$. |
| `pow-intertwines` | $aw=wb$ implies $a^k w = w b^k$. |

[Perturbation.agda](src/Polynomial/Perturbation.agda), for rings $R$, $S$ and an $(R,S)$-bimodule. For fixed $w$, the defect is $\delta(a,b)=a w-w b$.

| Agda | Mathematical content |
|---|---|
| `defect-+`, `defect-zero`, `defect-one` | $\delta$ is additive and vanishes at $(0,0)$ and $(1,1)$. |
| `defect-* : ∀ a a′ b b′ → δ (a R.* a′) (b S.* b′) ≈ᴹ a *ₗ δ a′ b′ +ᴹ δ a b *ᵣ b′` | Leibniz rule $\delta(aa',bb')=a\,\delta(a',b')+\delta(a,b)\,b'$. |
| `pow-defect : ∀ a b k → δ (a A.^ k) (b B.^ k) ≈ᴹ sum (λ (j : Fin k) → (a A.^ toℕ j) *ₗ (δ a b *ᵣ (b B.^ (k ∸ suc (toℕ j)))))` | $a^k w-w b^k=\sum_{j<k} a^j(aw-wb)\,b^{k-1-j}$. |
| `eval-defect` | Horner recursion: for $p=x+a\,p'$ and $q=y+b\,q'$, $\delta(p(a),q(b))=\delta(x,y)+a\,\delta(p'(a),q'(b))+\delta(a,b)\,q'(b)$. |

`eval-defect` is the algebraic step of the estimate $\lVert p(A)W-Wp(B)\rVert\le(\sum_k k\lvert p_k\rvert)\lVert AW-WB\rVert$ for contractions, Lean's [`norm_aeval_intertwine`][Blocks.lean] (with [`norm_pow_intertwine`][Blocks.lean] for powers) in Anthropic's formalization of [A counterexample to the invariant subspace problem on ℓ²][isp]. The Lean proofs state only the norm bounds; the identities here are the constructive algebraic counterpart, with no norm and no commutativity.

## Homogenization

[Homogeneous.agda](src/Polynomial/Homogeneous.agda), over a commutative ring. For $p$ of degree at most $k$, `H p y x` $=\sum_j p_j x^j y^{k-j}$ in Horner form.

| Agda | Mathematical content |
|---|---|
| `times-H : ∀ {k} c (p : Vec Carrier (suc k)) y x → H (times c p) y x ≈ (y + c * x) * H p y x` | Homogenizing $p\,(1+cz)$ multiplies by $y+cx$. |
| `flag-H` | $(y+w_{k-1}x)\cdots(y+w_0x)$ is the homogenization of $\prod_{i<k}(1+w_iz)$ (`roots w k`). |
| `Truncate.homogenise : ∀ y w k → Low (d ∸ 1) (tail (roots w k)) → flag y x w k ≈ y ^ k` | If $x^d=0$ and $\prod_{i<k}(1+w_iz)\equiv1\pmod{z^d}$, then $\prod_i(y+w_ix)=y^k$. |

This is Lean's [`homogenise`][Lemma2Setup.lean] with $w_i=-u_i$, used there for `yOp_pow_eq_zero`. Lean states it for commuting elements of a ℂ-algebra; the Agda statement needs a commutative ring, so it is a specialization. The hypothesis on the roots is a finite list of coefficients that can be computed. [OperatorExamples.agda](src/Polynomial/OperatorExamples.agda) computes $(1+z)(1-z)=1-z^2$ by `refl` and derives $(y-x)(y+x)=y^2$ for every integer $x$ with $x^2=0$.

## Chinese remainder theorem

[CRT.agda](src/Polynomial/CRT.agda), over any commutative ring with a coefficient normal form.

| Agda | Mathematical content |
|---|---|
| `Factor.At.product : ∀ a b → residue (P.mul a b) T.≈ residue a T.* residue b` | A residue map equal to `project` at a root of $X^n+1$ is multiplicative. |
| `Decode.correct : ∀ a b → multiply a b N.≈ᵖ row (P.mul a b)` | Interpolating products of residues recovers any coefficient row of the product that the residues observe at the nodes. |
| `Split.reconstruct : ∀ p → N.interpolate nodes units (values p) N.≈ᵖ p` | Values at $n$ roots of $X^n+1$ with invertible differences determine $p$. |
| `Split.realize : ∀ y i → values (N.interpolate nodes units y) i ≈ y i` | Every table of values is attained. |
| `Split.correct : ∀ a b → multiply a b N.≈ᵖ P.mul a b` | Pointwise multiplication followed by interpolation computes `mul`. |

Together, `reconstruct`, `realize` and `product` give the isomorphism $R[X]/(X^n+1)\cong R^n$ of the [Chinese remainder theorem](https://en.wikipedia.org/wiki/Chinese_remainder_theorem). Mathlib states the general theorem for pairwise coprime ideals as `Ideal.quotientInfRingEquivPiQuotient`.

[Examples.agda](src/Polynomial/Examples.agda) computes $(1+X^3)(1+2X)=-1+2X+X^3$ in $\mathbb{Z}[X]/(X^4+1)$ by `refl`.

## Provenance

| Module | Source | Change |
|---|---|---|
| `Polynomial.Vector` | Quest 30 `Shared/VectorPolynomial.agda` (`eval`, `eval-cong`) and `Shared/Negacyclic.agda` (`_≈ᵖ_`) | Generalized from commutative rings at level zero to semirings at any level; `eval` written as a fold. |
| `Polynomial.Division` | The `division` lemma of Quest 30 `PolynomialCRT/Newton.agda` | Quest 30 converted vectors to the dense `Poly` type of `DensePolynomial.agda` to reuse `DensePolynomialLaws.division`. The same two ring identities (`division-base`, `division-step`) are now proved on vectors, which removes the conversions `dense`, `dense-eval` and `quotient-eval`. |
| `Polynomial.Newton` | Quest 30 `PolynomialCRT/Newton.agda` | Same definitions and theorem statements, generalized to any universe levels. |
| `Polynomial.Convolution` | Quest 26 `Shared/AsymmetricConvolution.agda`, `Shared/PrefixEvaluation.agda`, `Shared/ConvolutionEvaluation.agda` | Sums over `Fin` are the standard library's `sum`, so `sum-fin-suc`, `sum-map` and `convolution-suc` hold by definition; `at` reads a vector instead of `toList`. |
| `Polynomial.Negacyclic` | Quest 26 `Shared/Negacyclic.agda`, `Shared/ConvolutionSplit.agda`, `Shared/NegacyclicProductEvaluation.agda`, and `reduce`, `eval-negacyclic` from `Shared/VectorPolynomial.agda` | Local `lookup-tabulate`, `lookup-zip` and `sum-zero` replaced by `Data.Vec.Properties` and `Algebra.Properties.Monoid.Sum`. |
| `Polynomial.Projection` | Quest 23 `PolynomialCRT/Projection.agda` and `Shared/MappedConvolutionEvaluation.agda` | `project-product` reuses `negacyclic-mul-eval` in the target ring. `split-map-eval`, used for the quadratic slots of ML-KEM, is derived from `convolution-map` and `full-convolution-eval`. |
| `Polynomial.NegacyclicLaws` | `Shared/NegacyclicBilinear.agda` of the ML-KEM development | Restated for `Fin`-indexed sums with the standard library's `sum-cong-≋`, `∑-distrib-+` and `*-distribˡ-sum`; `mul-scale-right` added for Ajtai commitments. |
| `Polynomial.CRT` | Quest 23 `PolynomialCRT/Reconstruction.agda` and `PolynomialCRT/Scalar.agda` | The identity homomorphism is the standard library's `Algebra.Morphism.Construct.Identity`. |
| `Polynomial.Shift`, `Polynomial.Truncated` | §2 of [the paper][isp] (blocks) and `IsBlock` in [Blocks.lean] | Constructive statements over semirings; the Lean development states blocks over ℂ and proves only `IsBlock.reach`, `IsBlock.finrank_eq` and `IsBlock.pow_eq_zero`. |
| `Polynomial.Intertwining`, `Polynomial.Perturbation` | Algebra behind `norm_pow_intertwine` and `norm_aeval_intertwine` in [Blocks.lean] | Constructive statements of the identities behind the Lean bounds, over bimodules; no Lean code is translated. |
| `Polynomial.Homogeneous` | `homog`, `flagProd`, `homogenise` in [Lemma2Setup.lean] | Port of the statement, specialized from commuting elements of a ℂ-algebra to a commutative ring. Lean's degree bookkeeping is replaced by length-indexed vectors. |

The Agda standard library has no coefficient-polynomial library. Its Horner normal forms in `Tactic.RingSolver.Core.Polynomial` are internal to the ring solver.

`DensePolynomial.agda` and `DensePolynomialLaws.agda` occur unchanged in Quest 15, Quest 28 and Quest 30, and as `Ring.DensePolynomial*` in agda-sumcheck. `Poly n` there is isomorphic to `Vec Carrier (suc n)`.

[Lagrange.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Lagrange.lean
[Div.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Div.lean
[Blocks.lean]: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Blocks.lean
[isp]: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf
[Lemma2Setup.lean]: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Lemma2Setup.lean#L117

[ParitySplit.agda](src/Polynomial/ParitySplit.agda) splits an even-length
coefficient vector into even and odd powers and proves the split/interleave
inverse laws and `eval-split`. [FRIFold.agda](src/Polynomial/FRIFold.agda)
uses the existing twisted fold to evaluate their linear combination. The
[folding tutorial](docs/fri-folding.md) gives a worked example and states the
limits of these coefficient-level results.
