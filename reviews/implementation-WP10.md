# Implementation report — WP10 (completion of §4: Corollary 4.2, upper bound; Corollary 4.3, boundary form)

2026-12-28. Files: `RudinDiag/Applications/CircleConvexity.lean`,
`RudinDiag/Applications/KhinchinUpper.lean`, `RudinDiag/Applications/DouglasBoundary.lean`.
Blueprint: [note 14](../blueprint/modules/14-khinchin-upper-douglas-boundary.md).

## Status

Everything is proved, with no `sorry`. No existing statement was changed. The other changes in Lean files are the imports
of `RudinDiag.lean`, the index and imports of `RudinDiag/MainResults.lean`, and one sentence in the module docstrings of
`Applications/Khinchin.lean` and `Applications/Douglas.lean`.

| Declaration | Content |
| --- | --- |
| `strictConvexOn_circleMoment`, `continuous_circleMoment` | $x\mapsto\int_{\mathbb T}\lvert b+\sqrt x\,\zeta\rvert^pdm$ is strictly convex on $[0,\infty)$ ($p>2$) and continuous ($p\ge0$) |
| `khinchin_upper_bound` | Corollary 4.2, upper bound, for every $d$ |
| `khinchin_bounds` | Corollary 4.2 as printed |
| `khinchinConstPow_eq`, `strictMono_khinchinConstPow` | `eq:Bpd`; strict monotonicity in $d$ |
| `khinchin_inequality`, `tendsto_khinchinConstPow` | the sharp inequality and the optimality of its constant |
| `radialLimit`, `ae_tendsto_radialLimit` | boundary values and their existence a.e. |
| `hardyNormPow₂_divDiff₂_eq_radialLimit` | the Hardy norm of $a[z_1,z_2]$ is the boundary integral, $p\ge1$ |
| `douglas_radialLimit_le`, `douglas_radialLimit_eq_iff` | Corollary 4.3 for every $a$ with $a'\in A^p$ |
| `douglas_formula_radialLimit` | Douglas' formula for every $a$ with $a'\in A^2$ |

## Differences from the first plan

* *Corollary 4.3.* The plan used the boundary functions of $H^2(\mathbb D^2)$ and the Poisson integral on $\mathbb T^2$. The
  proof passes to the boundary in one variable at a time instead. It needs only the monotonicity of circle means, and it
  gives equality of the Hardy norm and the boundary integral for all $p\ge1$.
* *Corollary 4.2.* The plan differentiated the circle moment once, as an area integral over a disc, and used that
  $|w|^{p-2}$ is subharmonic. The proof uses two radial derivative formulas in one real variable. The strict inequality comes
  from the strict monotonicity in $d$, not from the equality case of Jensen's inequality.

## Problems in the plan

None. Two points needed an argument that the plan did not give:
* *Pole on the circle.* The slice $z\mapsto(a(z)-a(\zeta_2))/(z-\zeta_2)$ has its pole on $\mathbb T$ (notebook, N84).
* *The exponent $0<p-2\le1$.* The monotonicity of $r\mapsto\int|b+r\zeta|^{p-2}dm$ is needed for all exponents $p-2>0$, while
  `circle_mean_mono` is stated for exponents $\ge1$ (blueprint 14, Lemma 2.2).

## Notebook

New entries N83–N89.
