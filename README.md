# Radial Upcrossing Inequalities for Nonnegative Subharmonic Functions on the Unit Disc (MathOverflow 464399)

This repository contains a self-contained Lean 4 resolution of [MathOverflow question 464399](https://mathoverflow.net/questions/464399) (posed by user `an_ordinary_mathematician` on February 18, 2024), together with the companion 14-page AMS paper in [`paper/mathoverflow_464399.pdf`](paper/mathoverflow_464399.pdf) ([LaTeX source](paper/mathoverflow_464399.tex)).

## Mathematical summary

For a nonnegative subharmonic function $f$ on an open neighborhood $U \subseteq \mathbb{C}$ of the closed unit disc $\overline{\mathbb{D}}$ and a threshold $\lambda > 0$, let $U_\lambda(f, \theta) \in [0, \infty]$ denote the supremum of $N \in \mathbb{N}$ admitting radii $0 \le x_0 < y_0 < \dots < x_{N-1} < y_{N-1} < 1$ with $f(x_j e^{i\theta}) = 0$ and $f(y_j e^{i\theta}) \ge \lambda$. MathOverflow question 464399 asks whether the radial counterpart of Doob's $[0, \lambda]$-upcrossing inequality, $\int_0^{2\pi} U_\lambda(f, \theta)\, d\theta \le \lambda^{-1} \int_0^{2\pi} f(e^{i\theta})\, d\theta$, holds universally, and what valid versions exist when it fails.

Over three Mathlib imports (`Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage`, `Mathlib.Analysis.SpecialFunctions.SmoothTransition`, and `Mathlib.MeasureTheory.Integral.CircleAverage`), we establish:

1. **Smooth and harmonic positive-part counterexamples** (`Mathoverflow464399.smooth_counterexample_all_lambda`, `Mathoverflow464399.mathoverflow_464399`, `Mathoverflow464399.harmonic_posPart_counterexample_all_lambda`): The constant-$1$ inequality fails for every $\lambda > 0$, both for $C^\infty$ nonnegative subharmonic functions on $D(0, R)$ ($R > 1$) with $f(0) = 0$, $U_\lambda(f, \theta) = 1$ for all $\theta \in \mathbb{R}$, and ratio approaching $2\pi / (2\pi - 1/50) > 1$, and for $f(z) = \max(0, \mathrm{Re}\, F(z))$ with $F$ holomorphic on $D(0, R)$ ($R > 1$) and $\mathrm{Re}\, F(0) = 0$.
2. **Universal first-upcrossing weak-type $(1, 1)$ bound and constant duality** (`Mathoverflow464399.first_upcrossing_measure_le`, `Mathoverflow464399.first_upcrossing_const_duality`): Every nonnegative upper-semicontinuous subharmonic $f$ on open $U \supseteq \overline{\mathbb{D}}$ satisfies $|\{\theta \in [0, 2\pi) : U_\lambda(f, \theta) \ge 1\}| \le (2/\lambda) \int_0^{2\pi} f(e^{i\theta})\, d\theta$, and the sharp smooth and general first-upcrossing constants coincide with the weak-type $(1, 1)$ norm of the circular Poisson radial maximal operator in $[2\pi / (2\pi - 1/50), 2]$.
3. **Sharp constant-$1$ regimes** (`Mathoverflow464399.radial_subharmonic_upcrossing_le`, `Mathoverflow464399.convex_subharmonic_upcrossing_le`, `Mathoverflow464399.constant_one_sharp`, `Mathoverflow464399.kakutani_walk_upcrossing_le`): The exact constant $1$ holds (and cannot be lowered to any $c < 1$) for radially symmetric nonnegative subharmonic functions, continuous convex nonnegative functions, and discrete isotropic Kakutani circle-step walks started at $0$ in $\overline{\mathbb{D}}$.

## Repository layout

- `Mathoverflow464399.lean` (6,801 lines): Self-contained Lean 4 formalization (namespace `Mathoverflow464399`, 134 declarations: 12 tactic-free public definitions, 9 public theorems, 113 private declarations) over three Mathlib imports, using only `propext`, `Classical.choice`, and `Quot.sound`.
- `Challenge.lean` (259 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all nine exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_464399.tex`, `paper/mathoverflow_464399.pdf`: Companion 14-page AMS paper aligned with `Mathoverflow464399.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
