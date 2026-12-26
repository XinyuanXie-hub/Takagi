# Takagi discrepancy on Farey fractions

## Real-variable reduction using the challenge import

To check the real-variable argument independently, run

```sh
lake build Takagi.Approximation
```

This builds three files. Their only external import is
`Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`, the same one used in
[Challenge.lean](Challenge.lean). They define the same τ and F independently,
so the placeholder proof in the challenge cannot enter the argument.

* [Transfer](Takagi/Transfer.lean) evaluates the mean of τ and the error on
  each grid. For a denominator $2^a m$ with $m$ odd, the centered grid sum is
  $-1/(2m)$. Subtracting the discrepancy at half the scale cancels all the
  even denominators. This gives two pointwise estimates for $s ≥ 1/2$.
  A bound $C n^s$ for $|X(n)|$ gives $4 C n^s$ for the discrepancy, and
  $C n^s$ for the absolute discrepancy gives $20 C n^s$ for $|X(n)|$.
* [Bounds](Takagi/Bounds.lean) proves the finite matrix criterion
  `farey_iff_dual` and $|X(n)-X(n-1)| ≤ 1$. The proof groups terms by
  least common multiple. Summing this bound proves the challenge for
  **ε ≥ 1/2** in `farey_of_half_le`.
* [Approximation](Takagi/Approximation.lean) gives another exact criterion,
  `farey_iff_approximation`, which permits approximate solutions at each N.
  It is independent of the long proof.

The sequence is defined by $X(0)=0$ and the triangular equations

$$
\sum_{d=1}^n X(\lfloor n/d\rfloor) = 1 \qquad (n\ge1).
$$

### Remaining estimate for 0 < ε < 1/2

One possible route uses only finite real weights. For every N, choose
$w_1,\dots,w_N$, and put $S_w(t)=\sum_{d=1}^t w_d\lfloor t/d\rfloor$.
It suffices to prove, with a constant independent of N,

$$
\left|\sum_{d=1}^N w_d\right|
+ \sum_{k=1}^N \left|1-S_w(\lfloor N/k\rfloor)\right|
\le C_\varepsilon N^{1/2+\varepsilon}.
$$

The left side bounds $|X(N)|$. Its minimum is exactly $|X(N)|$ because
$w_d=X(d)-X(d-1)$ interpolates 1 at every positive integer. That choice
still requires cancellation in the sum of the weights. The zero vector
gives the elementary bound N. The three files above do not establish
the smaller bound for every positive ε.

## Full argument

[Solution.lean](Solution.lean) proves the estimate directly for ε ≥ 1/2.
For 0 < ε < 1/2 the key task is cancellation among the jumps
$\mu(n)=X(n)-X(n-1)$. They have absolute value at most one and their
sum over the divisors of $n$ vanishes for $n>1$.

### An explicit cutoff

Replace $X(N)$, for $N\ge1$, by the weighted sum

$$
S(N)=\sum_{n=1}^N \mu(n)\bigl(1-(n/N)^N\bigr).
$$

For $1\le k<N$, Bernoulli's inequality gives $(k+1)^N\ge2k^N$.
Reading the powers backwards from $N^N$ bounds $|X(N)-S(N)|$ by
$1+1/2+1/4+\cdots=2$. [Ramp](Takagi/Ramp.lean) proves this directly
with the challenge import. This error fits every positive ε.

[RightZeta](Takagi/RightZeta.lean) defines the regularized zeta function
using the fractional part of a real variable. It differentiates directly
under the integral and identifies the Dirichlet series by integrating over
successive unit intervals. The divisor sum identity makes the series of
jumps its reciprocal after the pole is restored.

[Kernel](Takagi/Kernel.lean) evaluates the vertical integral for
$N/(s(s+N))$ by subtraction at $x=1$, reflection and a real integral.
[Vertical](Takagi/Vertical.lean) bounds the reciprocal on a strip.
[Shift](Takagi/Shift.lean) moves the line of integration, and
[Contour](Takagi/Contour.lean) sums the result and applies the error bound.
This is still a complex contour argument of Mellin type. The proof no
longer needs a smooth bump, Fourier inversion or a general inversion theorem.

The strip estimate only needs a small multiple of $\log t$ in the
exponent. For the analytic logarithm $J$, suppose $|J|$ is bounded
by $a$ and $b$ on disks of radii $d$ and $D$ respectively. For
$d\le r<D$, apply maximum modulus to $J(z)/z^k$ on the closed annulus.
On the disk of radius $r$ this gives

$$
|J(z)|\le a(r/d)^k + b(r/D)^k.
$$

Here $a$ is constant and $b$ grows at most like $\log t$. Choose the
integer $k$ once so that $(r/D)^k$ is sufficiently small. This avoids
three-lines interpolation. The disk bounds follow by applying maximum
modulus to a divided difference of $J/(2M-J)$ when $\Re J\le M$ and
$J(0)=0$.

### Where the main difficulty remains

`Takagi.triangular_bound_of_zero_free` assumes that the regularized
function has no zeros for $\operatorname{Re}(s)>1/2$. This has the strength
of the Riemann hypothesis. The full proof discharges the assumption with
`ResidueGrowth.Grid.via_weighted_bound` in [Solution.lean](Solution.lean).
It still uses weighted prime sums, tensor constructions and certificates,
prime valuations and congruences. Several steps have direct replacements.

* A finite sieve leaves a sum over integers with no excluded prime factor.
  It tends uniformly to one on each closed half-plane to the right of one.
  Differentiating the finite product and passing to the limit gives the
  weighted prime series. To pass to derivatives, the divided differences
  are uniformly Cauchy on a small circle and hence on the whole disk by
  maximum modulus. Their values at the center are the derivatives.
  For nonvanishing on the boundary, the local
  product has the form $X^2Y$ with $X,Y$ nonnegative and $2X+Y\le3$.
  The inequality $X^2Y\le1$ then follows by expanding $(X-1)^2(2X+1)$.
* To bound a coefficient of an analytic function, integrate polynomial
  partial sums divided by $z^{k+1}$ on a small circle. Only the term of
  degree $k$ contributes. Moving the integral to the larger circle gives
  the bound $M/R^k$ directly.
* [Newman](Takagi/Newman.lean) compares two finite Laplace integrals on
  rectangles. The difference cancels a pole and gives a short-interval
  estimate for prime weights. The analyticity needed across the imaginary
  axis follows from the residue hypothesis in `box_data`.
* [MeshGeometry](Takagi/MeshGeometry.lean) and [Mesh](Takagi/Mesh.lean)
  replace finite character averaging by a volume bound for a unit cube,
  orthogonal projections and rounding. The bound depends on the dimension
  of the space of tests. It no longer needs a count of the coefficient grid.
* At a finite set of nodes, products of linear factors give polynomials
  that are one at their chosen node and zero at all others. The resulting
  evaluation map is onto, hence injective by equality of dimensions.
  This gives interpolation without polynomial division.
* The auxiliary prime estimate uses elementary divisibility and binomial
  coefficients. If every prime through $2z^7$ were at most $y=z^5$, each
  positive integer up to $2z^7$ would be a product of three numbers at
  most $y$ for $z\ge4$. Then $(y!)^3$ would be a common multiple,
  contradicting a lower bound from the middle binomial coefficient.
  The three smaller cases are checked directly.
* [Coefficients](Takagi/Coefficients.lean) proves substitution and
  composition by truncating to the degree of the requested coefficient.
  Row translations in Solution.lean also use finite sums. The tables
  still encode formal series, but these proofs use no topology on the
  coefficient ring and require no convergence theorem.

## Verification and import audit

With the pinned Lean toolchain and Mathlib cache, run

```sh
lake build Takagi.Approximation Takagi.Coefficients Takagi.Contour Takagi.Newman Takagi.Mesh
lake build Solution
lake env python3 scripts/check-imports.py
```

The last line of `Solution.lean` prints the axioms of `Takagi.theorem_10_1`.
The separate challenge comparison uses `bash scripts/verify-comparator.sh`
on a Linux host with bubblewrap and user namespaces.

The audit requires Python 3.10 or later. It uses Lean's import parser for
the local files and reads the transitive graph from the compiled Mathlib
modules. Pass `--paths` to
list one shortest path to each additional Mathlib module. No local proof
file imports Mathlib outside analysis, measure theory and linear algebra.
The audit exits unsuccessfully if such an import is added to the solution.

| Mathlib modules | Count |
| --- | ---: |
| Challenge | 2,424 |
| Original solution | 3,131 |
| Previous revision (8318d5d) | 2,706 |
| Current solution | 2,640 |
| Additional modules relative to the challenge | 216 |
| Of those, outside the three directories | 32 |
| Of those, in NumberTheory | 0 |

Both files already load `Mathlib.NumberTheory.Divisors` and
`Mathlib.NumberTheory.Padics.PadicVal.Defs` through the challenge import.
The 32 additional transitive modules include one in RingTheory.
Several analysis imports reach `Polynomial.Pochhammer` through
`Mathlib.Analysis.SpecialFunctions.Pow.Deriv`. No modules under `Mathlib.Analysis.Fourier`
or `Mathlib.Analysis.MellinTransform` are added. The proof uses complex integrals as described above.
