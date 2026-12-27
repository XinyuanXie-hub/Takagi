# From the Hamming cube to the Riemann hypothesis

The **Takagi function** is defined by

```math
\tau(x)=\sum_{j=0}^{\infty}2^{-j}\,\mathrm{dist}(2^j x,\mathbb Z).
```

On the Hamming cube $Q_n=\lbrace 0,1\rbrace^n$, the first $m$ vertices in lexicographic order minimize the number of edges leaving a set of size $m$, giving the [edge-isoperimetric profile](https://arxiv.org/pdf/1202.2566#page=4)

```math
\min_{\substack{A\subseteq Q_n\\ |A|=m}}\frac{|\partial_e A|}{2^n}
=\tau\left(\frac{m}{2^n}\right).
```

![The 1,024 vertices of the Hamming cube fill in lexicographic order, grouped by Hamming weight, as the normalized edge boundary traces the Takagi function.](takagi-cube.gif)

<a name="theorem-10-1"></a>

**[Theorem 10.1](https://arxiv.org/pdf/1112.4205#page=19) (Kanemitsu and Yoshimoto).** Let $\mathcal F_N$ be the set of reduced fractions in $[0,1)$ with denominator at most $N$. The Riemann hypothesis holds if and only if, for every $\varepsilon>0$,

```math
\frac{1}{|\mathcal F_N|}\sum_{x\in\mathcal F_N}\tau(x)
=\frac12+O_\varepsilon\left(N^{-3/2+\varepsilon}\right).
```

Equivalently, since $|\mathcal F_N|\sim 3N^2/\pi^2$ and $\int_0^1\tau(x)\,dx=1/2$,

```math
\sum_{x\in\mathcal F_N}\tau(x)-|\mathcal F_N|\int_0^1\tau(x)\,dx
=O_\varepsilon\left(N^{1/2+\varepsilon}\right).
```

This project formally verifies the second estimate in [Lean](Solution.lean).

Since this equivalent formulation of the Riemann hypothesis can be stated without any algebraic input, our goal is to find a purely analytic proof.

## Verification

Check that [Challenge.lean](Challenge.lean) matches [Theorem 10.1](#theorem-10-1), then confirm that [`lake comparator`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator) succeeds.

1. Open the latest run in [GitHub Actions](https://github.com/XinyuanXie-hub/Takagi/actions).
2. Select “Verify the Challenge against Solution” and expand “Run Comparator with Lean, NanoDa, and con-ron”.
3. Check that all three kernels accept the proof and the log ends with `Your solution is okay!`
