# From the Hamming cube to the Riemann hypothesis

Choose 512 of the 1,024 vertices of the ten-dimensional cube. How few edges can connect your set to its complement?

The answer is **512**. With one more vertex, the minimum jumps to **520**. Divide both counts, vertices and boundary edges, by 1,024. As the set grows, the resulting points trace the **Takagi function**. The Riemann hypothesis enters when we ask how accurately rational points sample this graph.

![The 1,024 vertices of the ten-dimensional cube fill in lexicographic order, grouped by Hamming weight. A moving point traces the minimum edge boundary divided by 1,024 against the fraction selected.](takagi-cube.gif)

*Each dot on the left is a vertex. Teal dots belong to the set. On the right, the horizontal coordinate is the fraction selected. The height is the number of boundary edges divided by 1,024.*

## Which vertices should we choose?

Two vertices of $Q_n=\{0,1\}^n$ are neighbors if they differ in one coordinate. The **edge boundary** $\partial_e A$ consists of the edges with exactly one endpoint in $A$.

Read each binary string as an integer, with the leftmost bit most significant. The first $m$ strings in lexicographic order form the set $L_m$ of integers from $0$ to $m-1$. The [sharp edge-isoperimetric inequality][harper] says that whenever $|A|=m$,

$$
|\partial_e A|\ge |\partial_e L_m|.
$$

In dimension ten, the first 512 strings all start with $0$. Each has exactly one edge leaving the set, obtained by flipping the first bit. The next string is `1000000000`. It has one neighbor inside and nine outside. Adding it removes one boundary edge and creates nine, giving $512-1+9=520$.

Within each layer of the picture, the strings run in lexicographic order from left to right, filling each short column from top to bottom. If the next string has Hamming weight $k$ (the number of ones), its $k$ neighbors obtained by changing a $1$ to a $0$ come earlier. Its other $n-k$ neighbors come later. Thus

$$
|\partial_e L_{m+1}|-|\partial_e L_m|=n-2k.
$$

This explains why the graph goes both up and down as the set grows.

## How the Takagi function appears

Write $x=m/2^n$. How many boundary edges flip the **first bit**?

Until the set fills the first half of the cube, every selected vertex contributes one such edge. After that, every unselected vertex contributes one. Dividing by $2^n$ gives the triangular wave

$$
\phi(x)=\min(x,1-x) \qquad (0\le x\le 1).
$$

Extend it periodically by setting $\phi(x)=\operatorname{dist}(x,\mathbb Z)$. For the second bit, only a partially filled half can contribute. Repeating the count in each half gives $\phi(2x)/2$. For the third bit we repeat it in each quarter, giving $\phi(4x)/4$.

Adding the contributions of all coordinates gives the [exact profile][lev]

$$
\frac{|\partial_e L_m|}{2^n}
=\sum_{j=0}^{n-1}2^{-j}\phi(2^jx)
=T(x),
\qquad
T(x)=\sum_{j=0}^{\infty}2^{-j}\phi(2^jx).
$$

Why can we extend the sum to infinity? At $x=m/2^n$, every term with $j\ge n$ vanishes. The series converges uniformly since each term is at most $2^{-j-1}$. Since dyadic points are dense, **the Takagi function is the unique continuous extension of the edge-isoperimetric profiles of all finite cubes**.

At the first pause in the animation, $x=3/8$. Only the first three coordinates contribute, so

$$
T(3/8)=\frac38+\frac18+\frac18=\frac58.
$$

That is why 384 selected vertices give exactly 640 boundary edges.

The cube also explains why $T$ is **nowhere differentiable**. On each dyadic interval of length $2^{-n}$, the slope between the endpoints is exactly the boundary increment $n-2k$ computed above. Passing to either half appends one binary digit, so the slope changes by $+1$ or $-1$. If a finite derivative existed, the slopes on nested intervals shrinking to that point would have to converge.

## Two ways to sample the same curve

The triangle under $\phi$ has area $1/4$. Summing the areas of the smaller waves gives

$$
\int_0^1 T(x)\,dx=\frac14\sum_{j=0}^{\infty}2^{-j}=\frac12.
$$

**Dyadic sampling.** On the grid of mesh $2^{-n}$, each of the first $n$ waves has exactly its continuous average. The remaining waves vanish at every grid point. Hence

$$
\frac1{2^n}\sum_{m=0}^{2^n-1}T\left(\frac{m}{2^n}\right)
=\frac12-\frac1{2^{n+1}}.
$$

**Farey sampling.** Let $\mathcal F_N$ consist of the reduced fractions in $[0,1)$ with denominator at most $N$. For example,

$$
\mathcal F_4=\left\{0,\frac14,\frac13,\frac12,\frac23,\frac34\right\}.
$$

Compared with the grid of fourths, we have gained $1/3$ and $2/3$, while $1/2$ and $2/4$ count as one point. How fast does the average of $T$ over $\mathcal F_N$ approach $1/2$?

**Theorem ([Kanemitsu and Yoshimoto][ky]).** The Riemann hypothesis holds if and only if, for every $\varepsilon>0$,

$$
\left|\frac1{|\mathcal F_N|}\sum_{x\in\mathcal F_N}T(x)-\frac12\right|
=O_\varepsilon\left(N^{-3/2+\varepsilon}\right).
$$

Since $|\mathcal F_N|\sim 3N^2/\pi^2$, multiplying by the number of points gives the estimate in [Lagarias, Theorem 10.1][lagarias]. In terms of the unnormalized discrepancy $D(N)$, it reads

$$
D(N):=\sum_{x\in\mathcal F_N}\left(T(x)-\frac12\right)
=O_\varepsilon\left(N^{1/2+\varepsilon}\right).
$$

**Our goal.** Since this equivalent formulation of the Riemann hypothesis can be stated without any algebraic input, our goal is to find a purely analytic proof of the estimate. The current formalization still uses algebraic arguments to establish the zero-free condition.

## What we formalized in Lean

The main theorem [`Takagi.theorem_10_1`][solution] proves this last estimate for every $\varepsilon>0$. The cube gives a geometric interpretation. The [formal statement][challenge] starts with the series for $T$ and a finite union of rational grids. The equivalence with RH is the classical theorem cited above. Lagarias credits Kanemitsu and Yoshimoto for its announcement and Balasubramanian, Kanemitsu, and Yoshimoto for the detailed proof.

**Where does the arithmetic enter?** On a single grid, write the denominator as $q=2^a r$ with $r$ odd. The project proves the exact identity

$$
G(q):=\sum_{p=0}^{q-1}\left(T\left(\frac pq\right)-\frac12\right)
=-\frac1{2r}.
$$

The difficulty is counting each rational point once. A reduced fraction with denominator $b$ occurs on the grids with denominators $b,2b,3b,\ldots$. Counting those repetitions gives

$$
\sum_{q=1}^N G(q)=\sum_{d=1}^N D(\lfloor N/d\rfloor).
$$

To invert this identity, define $X(0)=0$ and determine $X(N)$ successively from

$$
\sum_{d=1}^N X(\lfloor N/d\rfloor)=1
\qquad(N\ge 1).
$$

This $X$ is the Mertens function. To see why, subtract the equations at $N$ and $N-1$. Only divisors $d$ of $N$ contribute a jump. Thus the jumps $X(d)-X(d-1)$ sum to zero over the divisors of each $N>1$. The first jump is $1$, so the jumps are precisely the values of the Möbius function.

The project proves the inversion formula

$$
D(N)=\sum_{q=1}^N G(q)X(\lfloor N/q\rfloor)
$$

and shows that the two bounds are equivalent for each fixed exponent $s\ge 1/2$,

$$
D(N)=O(N^s)\quad\Longleftrightarrow\quad X(N)=O(N^s).
$$

The main theorem proves the bound for every $s>1/2$. At $s=1/2$ the project proves only the equivalence.

| Lean source | Main result |
| --- | --- |
| [Transfer][transfer] | `grid_exact` evaluates $G(q)$. `farey_iff_triangular` proves the equivalence above. A bound with constant $C$ for $X$ gives $4C$ for $D$, and conversely $C$ for $D$ gives $20C$ for $X$. |
| [Bounds][bounds] | `farey_iff_dual` gives a finite matrix criterion. The bound on the jumps of $X$ proves the estimate directly for $\varepsilon\ge 1/2$. |
| [Approximation][approx] | `farey_iff_approximation` gives an equivalent problem of approximating the constant function $1$ by finite sums of floor functions. |
| [Ramp][ramp] and [Contour][contour] | A weighted sum approximates $X(N)$ with error at most $2$. A contour argument bounds this sum under the assumption that the regularized zeta function has no zeros in $\operatorname{Re}s>1/2$. |
| [Solution][solution] | `ResidueGrowth.Grid.via_weighted_bound` establishes the zero-free condition. The final theorem combines this with the contour estimate and the transfer to $D(N)$. |

This AI-assisted proof adapts earlier formalizations, including Siyuan Zhuang’s weighted prime sum argument and work from OpenAI’s math project and LeanClassics. See [NOTICE][notice] for attribution and the [technical notes][notes] for the proof and import audit.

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

[ky]: https://publi.math.unideb.hu/paper/597/download/10_5486_PMD_2000_2327.pdf
[harper]: https://www.cs.toronto.edu/~yuvalf/Harper.pdf
[lev]: https://arxiv.org/pdf/1202.2566#page=4
[lagarias]: https://arxiv.org/pdf/1112.4205#page=19
[solution]: https://github.com/XinyuanXie-hub/Takagi/blob/dfb87bc1c5b95bcf88231402edf8f3060230e9ce/Solution.lean#L171006
[challenge]: https://github.com/XinyuanXie-hub/Takagi/blob/main/Challenge.lean
[transfer]: https://github.com/XinyuanXie-hub/Takagi/blob/main/Takagi/Transfer.lean
[bounds]: https://github.com/XinyuanXie-hub/Takagi/blob/main/Takagi/Bounds.lean
[approx]: https://github.com/XinyuanXie-hub/Takagi/blob/main/Takagi/Approximation.lean
[ramp]: https://github.com/XinyuanXie-hub/Takagi/blob/main/Takagi/Ramp.lean
[contour]: https://github.com/XinyuanXie-hub/Takagi/blob/main/Takagi/Contour.lean
[notice]: https://github.com/XinyuanXie-hub/Takagi/blob/main/NOTICE
[notes]: https://github.com/XinyuanXie-hub/Takagi/blob/dfb87bc1c5b95bcf88231402edf8f3060230e9ce/README.md
