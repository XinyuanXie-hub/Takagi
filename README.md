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

[Solution.lean](Solution.lean) proves the estimate directly for ε ≥ 1/2
with `farey_of_half_le`. For 0 < ε < 1/2 the proof uses three steps.

1. [RightZeta](Takagi/RightZeta.lean) constructs the regularized zeta
   function by integrating the fractional part of a real variable. It proves
   the series identity on $\operatorname{Re}(s)>1$ by integrating over
   successive unit intervals. This replaces the harmonic sum asymptotics
   and the imported theory of zeta functions.
2. [Contour](Takagi/Contour.lean) uses the jumps of X directly as the
   coefficients of the reciprocal series. With the Mellin and Fourier
   estimates in [Integrals](Takagi/Integrals.lean), it proves
   `Takagi.triangular_bound_of_zero_free`. Its hypothesis `ZeroFreeRight`
   says that the regularized function has no zeros for
   $\operatorname{Re}(s)>1/2$. This has the strength of the Riemann hypothesis.
3. `ResidueGrowth.Grid.via_weighted_bound` in [Solution.lean](Solution.lean)
   supplies this hypothesis. The final theorem applies the contour estimate
   and transfers the bound for X to the Farey discrepancy.

**Where arithmetic remains.** The third step still uses the tensor argument
and a bound for weighted prime sums. A finite sieve gives the Euler product.
For the Fourier test, integration by parts bounds the squared transform
of a smooth bump by $C/(1+t^2)$, which gives an integrable kernel directly.
Integer factorization measures the sizes of rational coordinates at a prime
(`FactorSize`). The lemma `FactorSize.factorial_step` counts multiples of
$p$ in $n!$ by induction. Removing one $p$ from each multiple leaves the
same problem for $\lfloor n/p\rfloor!$. Binomial estimates give a prime
in a suitable interval and control a logarithmic sum over primes. [Coefficients](Takagi/Coefficients.lean)
derives the formal series operations used by the tensor argument from
finite polynomial calculations and continuity. It uses only the challenge
import. These changes remove library dependencies while retaining arithmetic
and algebra in the proof.

## Verification and import audit

With the pinned Lean toolchain and Mathlib cache, run

```sh
lake build Takagi.Approximation Takagi.Coefficients Takagi.Contour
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
| Revised solution | 2,706 |
| Additional modules relative to the challenge | 282 |
| Of those, outside the three directories | 50 |
| Of those, in NumberTheory | 0 |

Both files already load `Mathlib.NumberTheory.Divisors` and
`Mathlib.NumberTheory.Padics.PadicVal.Defs` through the challenge import.
The 50 additional transitive modules include two in RingTheory.
`LinearAlgebra.Lagrange` reaches `EuclideanDomain` through polynomial
division and `Polynomial.Pochhammer` through the Vandermonde determinant.
